/-
The complex of a cube of submodules, and reductions of it along pairs of faces.
-/
import Mathlib.LinearAlgebra.Isomorphisms
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.LinearAlgebra.Pi
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Tactic.Abel

/-!
# Complexes of cubes of submodules

A cube gives a submodule of one fixed module `M` to every vertex `v : ι → Bool` and a linear map
to every edge, the two composites around every square adding up to zero.  Its complex has in
degree `i` the vertices with `i` ones.  In the odd Khovanov theory the module is one exterior
algebra and the submodule of a vertex is the part of one quantum degree, so no second grading is
carried along.

A smaller family of submodules `N' ≤ N` that the edges keep is *relatively acyclic* in `N` if
every chain of `N` with boundary in `N'` is a boundary modulo `N'`.  The basic case is a family
of pairs: along one coordinate the quotient of the lower vertices maps bijectively to the
quotient of the upper ones.

## Main definitions and results

* `KhovanovOdd.ModCube`, `KhovanovOdd.ModCube.chains`, `KhovanovOdd.ModCube.diff`,
  `KhovanovOdd.ModCube.Homology`: the complex of a cube.
* `KhovanovOdd.ModCube.RelAcyclic`, `KhovanovOdd.ModCube.RelAcyclic.trans`,
  `KhovanovOdd.ModCube.relAcyclic_of_pairing`: removing one family of pairs after the other.
* `KhovanovOdd.ModCube.nonempty_homologyEquiv_of_face`: what is left is the complex of a face.
-/

namespace KhovanovOdd

open Function

/-- A cube of submodules of a module `M`: a submodule at every vertex and a linear map on every
edge, named by its lower end and its coordinate, with anticommuting squares. -/
structure ModCube (R M ι : Type*) [CommRing R] [AddCommGroup M] [Module R M] [DecidableEq ι] where
  /-- The submodule at a vertex. -/
  obj : (ι → Bool) → Submodule R M
  /-- The map along the edge that starts at `v` and changes the coordinate `c`. -/
  edge : (ι → Bool) → ι → M →ₗ[R] M
  edge_mem : ∀ v c, v c = false → ∀ x ∈ obj v, edge v c x ∈ obj (update v c true)
  anticomm : ∀ v a b, a ≠ b → v a = false → v b = false → ∀ x ∈ obj v,
    edge (update v a true) b (edge v a x) + edge (update v b true) a (edge v b x) = 0

namespace ModCube

variable {R M ι : Type*} [CommRing R] [AddCommGroup M] [Module R M] [DecidableEq ι] [Fintype ι]

/-- The number of coordinates of a vertex that are `1`. -/
def weight (v : ι → Bool) : ℤ := (Finset.univ.filter fun c => v c = true).card

/-- Changing a coordinate from `0` to `1` raises the weight by one. -/
theorem weight_update {v : ι → Bool} {c : ι} (h : v c = false) :
    weight (update v c true) = weight v + 1 := by
  unfold weight
  have : (Finset.univ.filter fun k => update v c true k = true) =
      insert c (Finset.univ.filter fun k => v k = true) := by
    ext k
    by_cases hk : k = c <;> simp [hk]
  rw [this, Finset.card_insert_of_notMem (by simp [h])]
  push_cast
  ring

variable (C : ModCube R M ι)

/-- The chains of degree `i` of the cube with values in a family `N` of submodules. -/
def chainsOf (N : (ι → Bool) → Submodule R M) (i : ℤ) : Submodule R ((ι → Bool) → M) :=
  Submodule.pi Set.univ fun v => if weight v = i then N v else ⊥

omit [DecidableEq ι] in
/-- Membership in the chains of a degree, vertex by vertex. -/
theorem mem_chainsOf {N : (ι → Bool) → Submodule R M} {i : ℤ} {x : (ι → Bool) → M} :
    x ∈ chainsOf N i ↔ ∀ v, x v ∈ N v ∧ (weight v ≠ i → x v = 0) := by
  unfold chainsOf
  simp only [Submodule.mem_pi, Set.mem_univ, true_implies]
  refine forall_congr' fun v => ?_
  by_cases h : weight v = i
  · simp [h]
  · simp only [h, if_false, Submodule.mem_bot, ne_eq, not_false_eq_true, true_implies]
    exact ⟨fun e => ⟨e ▸ zero_mem _, e⟩, fun e => e.2⟩

/-- The chains of degree `i` of a cube. -/
abbrev chains (i : ℤ) : Submodule R ((ι → Bool) → M) := chainsOf C.obj i

/-- The differential: at a vertex, the sum of the edges that end there. -/
def diff : ((ι → Bool) → M) →ₗ[R] ((ι → Bool) → M) :=
  LinearMap.pi fun v => ∑ c : ι,
    if v c = true then (C.edge (update v c false) c).comp (LinearMap.proj (update v c false))
    else 0

/-- The differential at a vertex. -/
theorem diff_apply (x : (ι → Bool) → M) (v : ι → Bool) :
    C.diff x v = ∑ c : ι,
      if v c = true then C.edge (update v c false) c (x (update v c false)) else 0 := by
  simp only [diff, LinearMap.pi_apply, LinearMap.sum_apply]
  exact Finset.sum_congr rfl fun c _ => by split <;> simp

/-- The homology of a cube in degree `i`: cycles modulo boundaries. -/
abbrev Homology (i : ℤ) : Type _ :=
  ↥(LinearMap.ker C.diff ⊓ C.chains i) ⧸
    ((C.chains (i - 1)).map C.diff).comap (LinearMap.ker C.diff ⊓ C.chains i).subtype

/-- A family of submodules of a cube that the edges keep. -/
def IsStable (N : (ι → Bool) → Submodule R M) : Prop :=
  ∀ v c, v c = false → ∀ x ∈ N v, C.edge v c x ∈ N (update v c true)

omit [Fintype ι] in
/-- The submodules of a cube are kept by its edges. -/
theorem isStable_obj : C.IsStable C.obj := C.edge_mem

variable {C}

/-- The differential of a chain in a stable family is in the family, one degree higher. -/
theorem IsStable.diff_mem {N : (ι → Bool) → Submodule R M} (hN : C.IsStable N) {i : ℤ}
    {x : (ι → Bool) → M} (hx : x ∈ chainsOf N i) : C.diff x ∈ chainsOf N (i + 1) := by
  rw [mem_chainsOf] at hx ⊢
  intro v
  rw [diff_apply]
  constructor
  · refine sum_mem fun c _ => ?_
    by_cases h : v c = true
    · rw [if_pos h]
      have := hN (update v c false) c (by simp) _ (hx _).1
      rwa [update_idem, update_eq_self_iff.2 h.symm] at this
    · rw [if_neg h]
      exact zero_mem _
  · intro hv
    refine Finset.sum_eq_zero fun c _ => ?_
    by_cases h : v c = true
    · rw [if_pos h, (hx _).2, map_zero]
      intro hw
      apply hv
      have := weight_update (v := update v c false) (c := c) (by simp)
      rw [update_idem, update_eq_self_iff.2 h.symm] at this
      omega
    · rw [if_neg h]

/-- The differential of a cube squares to zero on its chains. -/
theorem diff_diff {i : ℤ} {x : (ι → Bool) → M} (hx : x ∈ C.chains i) :
    C.diff (C.diff x) = 0 := by
  rw [mem_chainsOf] at hx
  funext u
  let F : ι × ι → M := fun p =>
    if u p.1 = true ∧ u p.2 = true ∧ p.1 ≠ p.2 then
      C.edge (update u p.1 false) p.1 (C.edge (update (update u p.1 false) p.2 false) p.2
        (x (update (update u p.1 false) p.2 false)))
    else 0
  have key : C.diff (C.diff x) u = ∑ p : ι × ι, F p := by
    rw [diff_apply, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun c _ => ?_
    by_cases hc : u c = true
    · rw [if_pos hc, diff_apply, map_sum]
      refine Finset.sum_congr rfl fun b _ => ?_
      show _ = F (c, b)
      by_cases hb : b = c
      · subst hb
        simp [F]
      · by_cases hu : u b = true
        · simp [F, hc, hu, hb, Ne.symm hb]
        · simp [F, hc, hu, hb, Ne.symm hb]
    · rw [if_neg hc]
      exact (Finset.sum_eq_zero fun b _ => by simp [F, hc]).symm
  rw [key, Pi.zero_apply]
  refine Finset.sum_involution (fun p _ => p.swap) (fun p _ => ?_) (fun p _ hp => ?_)
    (fun _ _ => Finset.mem_univ _) (fun _ _ => rfl)
  · obtain ⟨a, b⟩ := p
    show F (a, b) + F (b, a) = 0
    by_cases h : u a = true ∧ u b = true ∧ a ≠ b
    · obtain ⟨ha, hb, hab⟩ := h
      simp only [F, ha, hb, hab, hab.symm, ne_eq, not_false_eq_true, and_self, if_true]
      rw [update_comm hab.symm false false u]
      have e1 : update (update (update u a false) b false) b true = update u a false := by
        rw [update_idem, update_eq_self_iff, update_of_ne hab.symm, hb]
      have e2 : update (update (update u a false) b false) a true = update u b false := by
        rw [update_comm hab, update_idem, update_eq_self_iff, update_of_ne hab, ha]
      have := C.anticomm (update (update u a false) b false) b a hab.symm (by simp)
        (by simp [update_of_ne hab]) _ (hx _).1
      rwa [e1, e2] at this
    · have h' : ¬ (u b = true ∧ u a = true ∧ b ≠ a) := fun ⟨x, y, z⟩ => h ⟨y, x, z.symm⟩
      simp [F, h, h']
  · intro h
    obtain ⟨a, b⟩ := p
    have hab : b = a := congrArg Prod.fst h
    subst hab
    exact hp (by simp [F])

variable (C)

/-- `N'` is relatively acyclic in `N`: every chain of `N` whose boundary lies in `N'` is a
boundary of a chain of `N`, modulo `N'`. -/
def RelAcyclic (N N' : (ι → Bool) → Submodule R M) : Prop :=
  ∀ i, ∀ x ∈ chainsOf N i, (∀ v, C.diff x v ∈ N' v) →
    ∃ y ∈ chainsOf N (i - 1), ∀ v, (x - C.diff y) v ∈ N' v

variable {C}

/-- A family is relatively acyclic in itself. -/
theorem RelAcyclic.refl (N : (ι → Bool) → Submodule R M) : C.RelAcyclic N N :=
  fun i x hx _ => ⟨0, zero_mem _, fun v => by
    simpa using ((mem_chainsOf.1 hx) v).1⟩

/-- Relative acyclicity is transitive along a descending chain of families of the cube. -/
theorem RelAcyclic.trans {N₁ N₂ N₃ : (ι → Bool) → Submodule R M}
    (h₁ : ∀ v, N₁ v ≤ C.obj v) (h₁₂ : ∀ v, N₂ v ≤ N₁ v) (h₂₃ : ∀ v, N₃ v ≤ N₂ v)
    (hs : C.IsStable N₁) (a : C.RelAcyclic N₁ N₂) (b : C.RelAcyclic N₂ N₃) :
    C.RelAcyclic N₁ N₃ := by
  intro i x hx hdx
  obtain ⟨y, hy, hxy⟩ := a i x hx fun v => h₂₃ v (hdx v)
  have hy' : y ∈ C.chains (i - 1) :=
    mem_chainsOf.2 fun v => ⟨h₁ v ((mem_chainsOf.1 hy) v).1, ((mem_chainsOf.1 hy) v).2⟩
  have hdy := hs.diff_mem hy
  rw [sub_add_cancel] at hdy
  have hz : x - C.diff y ∈ chainsOf N₂ i := mem_chainsOf.2 fun v =>
    ⟨hxy v, ((mem_chainsOf.1 (sub_mem hx hdy)) v).2⟩
  obtain ⟨w, hw, hzw⟩ := b i _ hz fun v => by
    rw [map_sub, diff_diff hy', sub_zero]
    exact hdx v
  refine ⟨y + w, add_mem hy (mem_chainsOf.2 fun v =>
    ⟨h₁₂ v ((mem_chainsOf.1 hw) v).1, ((mem_chainsOf.1 hw) v).2⟩), fun v => ?_⟩
  have e : x - C.diff (y + w) = x - C.diff y - C.diff w := by rw [map_add]; abel
  rw [e]
  exact hzw v

/-- **A family of pairs is acyclic.**  If along the coordinate `c` the map of the lower quotient
`N / N'` to the upper one is bijective at every vertex, then `N'` is relatively acyclic in
`N`. -/
theorem relAcyclic_of_pairing {N N' : (ι → Bool) → Submodule R M} (hN : ∀ v, N v ≤ C.obj v)
    (hs : C.IsStable N) (hs' : C.IsStable N') (c : ι)
    (hsurj : ∀ v, v c = false → ∀ y ∈ N (update v c true),
      ∃ x ∈ N v, y - C.edge v c x ∈ N' (update v c true))
    (hinj : ∀ v, v c = false → ∀ x ∈ N v, C.edge v c x ∈ N' (update v c true) → x ∈ N' v) :
    C.RelAcyclic N N' := by
  classical
  intro i x hx hdx
  have hx' := mem_chainsOf.1 hx
  have hch : ∀ v, ∃ y, (y ∈ N v) ∧ (v c ≠ false ∨ weight v ≠ i - 1 → y = 0) ∧
      (v c = false → x (update v c true) - C.edge v c y ∈ N' (update v c true)) := by
    intro v
    by_cases hv : v c = false
    · by_cases hw : weight v = i - 1
      · obtain ⟨y, hy, h⟩ := hsurj v hv _ (hx' _).1
        exact ⟨y, hy, fun e => absurd e (by simp [hv, hw]), fun _ => h⟩
      · refine ⟨0, zero_mem _, fun _ => rfl, fun _ => ?_⟩
        rw [(hx' _).2 (by rw [weight_update hv]; omega), map_zero, sub_zero]
        exact zero_mem _
    · exact ⟨0, zero_mem _, fun _ => rfl, fun e => absurd e hv⟩
  choose y hy hy0 hyx using hch
  have hyc : y ∈ chainsOf N (i - 1) :=
    mem_chainsOf.2 fun v => ⟨hy v, fun h => hy0 v (Or.inr h)⟩
  have hyC : y ∈ C.chains (i - 1) :=
    mem_chainsOf.2 fun v => ⟨hN v (hy v), fun h => hy0 v (Or.inr h)⟩
  refine ⟨y, hyc, ?_⟩
  have hdy := hs.diff_mem hyc
  rw [sub_add_cancel] at hdy
  -- the upper vertices: only the edge along `c` reaches them from `y`
  have hup : ∀ v, v c = true → (x - C.diff y) v ∈ N' v := by
    intro v hv
    rw [Pi.sub_apply, diff_apply, Finset.sum_eq_single c, if_pos hv]
    · have := hyx (update v c false) (by simp)
      rwa [update_idem, update_eq_self_iff.2 hv.symm] at this
    · intro b _ hb
      by_cases h : v b = true
      · rw [if_pos h, hy0 _ (Or.inl (by simp [update_of_ne (Ne.symm hb), hv])), map_zero]
      · rw [if_neg h]
    · simp
  intro v
  cases hv : v c with
  | true => exact hup v hv
  | false =>
    set z := x - C.diff y with hz
    have hzc : z ∈ chainsOf N i := sub_mem hx hdy
    refine hinj v hv _ ((mem_chainsOf.1 hzc) v).1 ?_
    have hd : C.diff z (update v c true) ∈ N' (update v c true) := by
      rw [hz, map_sub, diff_diff hyC, sub_zero]
      exact hdx _
    rw [diff_apply, ← Finset.add_sum_erase _ _ (Finset.mem_univ c), if_pos (update_self ..),
      update_idem, (update_eq_self_iff.2 hv.symm : update v c false = v)] at hd
    refine (Submodule.add_mem_iff_left _ (sum_mem fun b hb => ?_)).1 hd
    have hb' : b ≠ c := (Finset.mem_erase.1 hb).1
    by_cases h : update v c true b = true
    · rw [if_pos h]
      have hw : update (update v c true) b false c = true := by
        rw [update_of_ne (Ne.symm hb'), update_self]
      have := hs' (update (update v c true) b false) b (by simp) _ (hup _ hw)
      rwa [update_idem, update_eq_self_iff.2 h.symm] at this
    · rw [if_neg h]
      exact zero_mem _

variable {M' ι' : Type*} [AddCommGroup M'] [Module R M'] [DecidableEq ι'] [Fintype ι']

/-- **Reduction of a cube to a face.**  Let `N` be a family of the cube `C` with acyclic
quotient, `K ≤ N` an acyclic family, and let the submodules of the cube `C'` be the quotients
`N / K` on the face `ext`, by maps `g`.  Off the face `N = K`; the edges that enter the face
from outside start at vertices where `N` vanishes; on the face the edges of `C` induce those
of `C'`; and `ext` raises the weight by `a`.  Then the homology of `C` in degree `i + a` is that
of `C'` in degree `i`. -/
theorem nonempty_homologyEquiv_of_face {C' : ModCube R M' ι'}
    {N K : (ι → Bool) → Submodule R M} (hN : ∀ v, N v ≤ C.obj v) (hs : C.IsStable N)
    (hKN : ∀ v, K v ≤ N v) (hQ : C.RelAcyclic C.obj N) (hK : C.RelAcyclic K fun _ => ⊥)
    (ext : (ι' → Bool) → ι → Bool) (hext : Injective ext) (j : ι' → ι) (hj : Injective j)
    (ext_apply : ∀ w c, ext w (j c) = w c)
    (ext_update : ∀ w c b, ext (update w c b) = update (ext w) (j c) b)
    (a : ℤ) (hweight : ∀ w, weight (ext w) = weight w + a)
    (hoff : ∀ v, v ∉ Set.range ext → N v ≤ K v)
    (henter : ∀ w c, ext w c = true → c ∉ Set.range j → N (update (ext w) c false) = ⊥)
    (g : (ι' → Bool) → M →ₗ[R] M')
    (hg : ∀ w, ∀ x ∈ N (ext w), g w x ∈ C'.obj w)
    (hgsurj : ∀ w, ∀ y ∈ C'.obj w, ∃ x ∈ N (ext w), g w x = y)
    (hgker : ∀ w, ∀ x ∈ N (ext w), g w x = 0 ↔ x ∈ K (ext w))
    (hcomm : ∀ w c, w c = false → ∀ x ∈ N (ext w),
      g (update w c true) (C.edge (ext w) (j c) x) = C'.edge w c (g w x))
    (i : ℤ) : Nonempty (C.Homology (i + a) ≃ₗ[R] C'.Homology i) := by
  classical
  let π : ((ι → Bool) → M) →ₗ[R] ((ι' → Bool) → M') :=
    LinearMap.pi fun w => (g w).comp (LinearMap.proj (ext w))
  have hπ : ∀ x w, π x w = g w (x (ext w)) := fun _ _ => rfl
  have hπmem : ∀ i, ∀ x ∈ chainsOf N (i + a), π x ∈ C'.chains i := by
    intro i x hx
    refine mem_chainsOf.2 fun w => ⟨hg w _ ((mem_chainsOf.1 hx) _).1, fun hw => ?_⟩
    rw [hπ, ((mem_chainsOf.1 hx) _).2 (by rw [hweight]; omega), map_zero]
  have hπd : ∀ i, ∀ x ∈ chainsOf N i, π (C.diff x) = C'.diff (π x) := by
    intro i x hx
    funext w
    rw [hπ, diff_apply, diff_apply, map_sum]
    refine (Finset.sum_of_injOn j hj.injOn (fun _ _ => Finset.mem_univ _) ?_ ?_).symm
    · intro c _ hc
      have hc' : c ∉ Set.range j := by
        rintro ⟨c', rfl⟩
        exact hc ⟨c', Finset.mem_univ _, rfl⟩
      by_cases h : ext w c = true
      · have h0 := ((mem_chainsOf.1 hx) (update (ext w) c false)).1
        rw [henter w c h hc', Submodule.mem_bot] at h0
        rw [if_pos h, h0, map_zero, map_zero]
      · rw [if_neg h, map_zero]
    · intro c _
      rw [ext_apply]
      by_cases h : w c = true
      · rw [if_pos h, if_pos h, hπ, ext_update]
        have := hcomm (update w c false) c (by simp) _ ((mem_chainsOf.1 hx) _).1
        rw [update_idem, update_eq_self_iff.2 h.symm, ext_update] at this
        exact this.symm
      · rw [if_neg h, if_neg h, map_zero]
  have hπsurj : ∀ i, ∀ y ∈ C'.chains i, ∃ x ∈ chainsOf N (i + a), π x = y := by
    intro i y hy
    have hch : ∀ w, ∃ x ∈ N (ext w), g w x = y w ∧ (weight w ≠ i → x = 0) := by
      intro w
      by_cases h : weight w = i
      · obtain ⟨x, hx, e⟩ := hgsurj w _ ((mem_chainsOf.1 hy) w).1
        exact ⟨x, hx, e, fun n => absurd h n⟩
      · exact ⟨0, zero_mem _, by rw [map_zero, ((mem_chainsOf.1 hy) w).2 h], fun _ => rfl⟩
    choose f hf hgf hf0 using hch
    refine ⟨Function.extend ext f 0, mem_chainsOf.2 fun v => ?_, funext fun w => ?_⟩
    · by_cases hv : v ∈ Set.range ext
      · obtain ⟨w, rfl⟩ := hv
        rw [hext.extend_apply]
        exact ⟨hf w, fun h => hf0 w fun e => h (by rw [hweight, e])⟩
      · rw [extend_apply' _ _ _ hv]
        exact ⟨zero_mem _, fun _ => rfl⟩
    · rw [hπ, hext.extend_apply, hgf]
  have hπker : ∀ i, ∀ x ∈ chainsOf N i, π x = 0 → x ∈ chainsOf K i := by
    intro i x hx h0
    refine mem_chainsOf.2 fun v => ⟨?_, ((mem_chainsOf.1 hx) v).2⟩
    by_cases hv : v ∈ Set.range ext
    · obtain ⟨w, rfl⟩ := hv
      exact (hgker w _ ((mem_chainsOf.1 hx) _).1).1 (congrFun h0 w)
    · exact hoff v hv ((mem_chainsOf.1 hx) v).1
  -- the cycles of `N` reach all of both homologies, with the same boundaries
  let A := LinearMap.ker C.diff ⊓ chainsOf N (i + a)
  let φ : ↥A →ₗ[R] C.Homology (i + a) :=
    (Submodule.mkQ _).comp (LinearMap.codRestrict _ A.subtype fun x =>
      ⟨x.2.1, mem_chainsOf.2 fun v =>
        ⟨hN v ((mem_chainsOf.1 x.2.2) v).1, ((mem_chainsOf.1 x.2.2) v).2⟩⟩)
  let ψ : ↥A →ₗ[R] C'.Homology i :=
    (Submodule.mkQ _).comp (LinearMap.codRestrict _ (π.comp A.subtype) fun x => by
      refine ⟨?_, hπmem i _ x.2.2⟩
      show C'.diff (π x.1) = 0
      rw [← hπd _ _ x.2.2, show C.diff x.1 = 0 from x.2.1, map_zero])
  have hφ : Surjective φ := by
    intro q
    obtain ⟨⟨x, hxd, hxc⟩, rfl⟩ := Submodule.mkQ_surjective _ q
    have hxd' : C.diff x = 0 := hxd
    obtain ⟨y, hy, hxy⟩ := hQ _ x hxc fun v => by
      rw [hxd']
      exact zero_mem _
    have hdy := C.isStable_obj.diff_mem hy
    rw [sub_add_cancel] at hdy
    refine ⟨⟨x - C.diff y, ?_, ?_⟩, ?_⟩
    · show C.diff _ = 0
      rw [map_sub, diff_diff hy, hxd', sub_zero]
    · exact mem_chainsOf.2 fun v => ⟨hxy v, ((mem_chainsOf.1 (sub_mem hxc hdy)) v).2⟩
    · refine (Submodule.Quotient.eq _).2 ⟨-y, neg_mem hy, ?_⟩
      show C.diff (-y) = x - C.diff y - x
      rw [map_neg]
      abel
  have hψ : Surjective ψ := by
    intro q
    obtain ⟨⟨y, hyd, hyc⟩, rfl⟩ := Submodule.mkQ_surjective _ q
    obtain ⟨x, hx, rfl⟩ := hπsurj i y hyc
    have hd : C.diff x ∈ chainsOf K (i + a + 1) :=
      hπker _ _ (hs.diff_mem hx) (by rw [hπd _ _ hx]; exact hyd)
    obtain ⟨k, hk, hkx⟩ := hK _ _ hd fun v => by
      rw [diff_diff (mem_chainsOf.2 fun v =>
        ⟨hN v ((mem_chainsOf.1 hx) v).1, ((mem_chainsOf.1 hx) v).2⟩)]
      exact zero_mem _
    rw [add_sub_cancel_right] at hk
    have hkN : k ∈ chainsOf N (i + a) := mem_chainsOf.2 fun v =>
      ⟨hKN v ((mem_chainsOf.1 hk) v).1, ((mem_chainsOf.1 hk) v).2⟩
    have hπk : π k = 0 := funext fun w =>
      (hgker w _ (hKN _ ((mem_chainsOf.1 hk) _).1)).2 ((mem_chainsOf.1 hk) _).1
    refine ⟨⟨x - k, ?_, sub_mem hx hkN⟩, ?_⟩
    · show C.diff (x - k) = 0
      funext v
      rw [map_sub]
      exact hkx v
    · refine congrArg (Submodule.mkQ _) (Subtype.ext ?_)
      show π (x - k) = π x
      rw [map_sub, hπk, sub_zero]
  have hker : LinearMap.ker φ = LinearMap.ker ψ := by
    ext ⟨x, hxd, hxc⟩
    have hxd' : C.diff x = 0 := hxd
    constructor
    · intro h
      obtain ⟨y, hy, e⟩ := (Submodule.Quotient.mk_eq_zero _).1 h
      have e' : C.diff y = x := e
      obtain ⟨z, hz, hyz⟩ := hQ _ y hy fun v => by
        rw [e']
        exact ((mem_chainsOf.1 hxc) v).1
      have hdz := C.isStable_obj.diff_mem hz
      rw [sub_add_cancel] at hdz
      have hyN : y - C.diff z ∈ chainsOf N (i - 1 + a) := by
        refine mem_chainsOf.2 fun v => ⟨hyz v, fun hv => ?_⟩
        exact ((mem_chainsOf.1 (sub_mem hy hdz)) v).2 (by omega)
      refine (Submodule.Quotient.mk_eq_zero _).2 ⟨π (y - C.diff z), hπmem _ _ hyN, ?_⟩
      show C'.diff (π (y - C.diff z)) = π x
      rw [← hπd _ _ hyN, map_sub, diff_diff hz, e', sub_zero]
    · intro h
      obtain ⟨y, hy, e⟩ := (Submodule.Quotient.mk_eq_zero _).1 h
      have e' : C'.diff y = π x := e
      obtain ⟨u, hu, rfl⟩ := hπsurj _ y hy
      have hdu := hs.diff_mem hu
      rw [show i - 1 + a + 1 = i + a by ring] at hdu
      have huC : u ∈ C.chains (i - 1 + a) := mem_chainsOf.2 fun v =>
        ⟨hN v ((mem_chainsOf.1 hu) v).1, ((mem_chainsOf.1 hu) v).2⟩
      have hd : x - C.diff u ∈ chainsOf K (i + a) := by
        refine hπker _ _ (sub_mem hxc hdu) ?_
        rw [map_sub, hπd _ _ hu, e', sub_self]
      obtain ⟨k, hk, hkx⟩ := hK _ _ hd fun v => by
        rw [map_sub, diff_diff huC, hxd', sub_zero]
        exact zero_mem _
      refine (Submodule.Quotient.mk_eq_zero _).2 ⟨u + k, add_mem ?_ ?_, ?_⟩
      · rwa [show i + a - 1 = i - 1 + a by ring]
      · exact mem_chainsOf.2 fun v =>
          ⟨hN v (hKN v ((mem_chainsOf.1 hk) v).1), ((mem_chainsOf.1 hk) v).2⟩
      · show C.diff (u + k) = x
        funext v
        have h0 := hkx v
        rw [Submodule.mem_bot, Pi.sub_apply, Pi.sub_apply, sub_eq_zero] at h0
        rw [map_add, Pi.add_apply, ← h0]
        abel
  exact ⟨(φ.quotKerEquivOfSurjective hφ).symm.trans
    ((Submodule.quotEquivOfEq _ _ hker).trans (ψ.quotKerEquivOfSurjective hψ))⟩

end ModCube

end KhovanovOdd
