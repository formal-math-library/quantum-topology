import Mathlib.GroupTheory.FinitelyPresentedGroup
import Mathlib.GroupTheory.GroupAction.Quotient
import Mathlib.Data.List.Chain

/-!
# Presentations of groups acting on simply connected graphs with cells

Let a group `G` act on a set `V` with a symmetric invariant adjacency relation `E` that connects
`V`, and let `C` be a finite set of closed walks. Suppose that the neighbours of a vertex `v` fall
into finitely many orbits of `stabilizer G v`, that the stabilisers of the edges at `v` are
finitely generated, and that every labelling of the edges by a group which is trivial around all
translates of the walks in `C` is a coboundary (connectedness and simple connectedness of the
two-dimensional complex). Then `G` is the quotient of the free product of `stabilizer G v` with a
free group of finite rank by the normal closure of finitely many elements (K. S. Brown's theorem,
in the one-orbit case).

## Main results

* `MulAction.exists_coprod_freeGroup_of_simplyConnected`
-/

open Monoid

namespace MulAction

universe u w

variable {G : Type u} [Group G] {V : Type w} [MulAction G V]

/-- The product of an edge labelling along a walk, given as the list of its vertices. -/
def walkProd {K : Type*} [Monoid K] (φ : V → V → K) : List V → K
  | a :: b :: l => φ a b * walkProd φ (b :: l)
  | _ => 1

/-- The group maps walks to walks. -/
lemma isChain_smul {E : V → V → Prop} (hsmul : ∀ (g : G) a b, E a b → E (g • a) (g • b))
    (g : G) : ∀ {l : List V}, l.IsChain E → (l.map (g • ·)).IsChain E
  | [], _ => by simp
  | [_], _ => by simp
  | a :: b :: l, h => by
    rw [List.isChain_cons_cons] at h
    simp only [List.map_cons, List.isChain_cons_cons]
    exact ⟨hsmul g a b h.1, isChain_smul hsmul g h.2⟩

variable (v : V) {k : ℕ} (h : Fin k → G)

/-- The map from the free product of the stabiliser of `v` with a free group to `G`. -/
abbrev coprodToGroup : Coprod (stabilizer G v) (FreeGroup (Fin k)) →* G :=
  Coprod.lift (stabilizer G v).subtype (FreeGroup.lift h)

variable (N : Subgroup (Coprod (stabilizer G v) (FreeGroup (Fin k)))) [N.Normal]

/-- The subgroup of the quotient by `N` that comes from the stabiliser of `v`. -/
abbrev stabImage : Subgroup (Coprod (stabilizer G v) (FreeGroup (Fin k)) ⧸ N) :=
  ((QuotientGroup.mk' N).comp Coprod.inl).range

/-- The vertices of the covering of `V` that the quotient by `N` defines. -/
abbrev CoverVertex : Type u :=
  (Coprod (stabilizer G v) (FreeGroup (Fin k)) ⧸ N) ⧸ stabImage v N

/-- The vertex of the covering given by an element of the free product. -/
abbrev toCover (x : Coprod (stabilizer G v) (FreeGroup (Fin k))) : CoverVertex v N :=
  QuotientGroup.mk (QuotientGroup.mk' N x)

/-- The endpoint `z` of the lift starting at `y` of the edge that leads to `w`. -/
def IsEdgeLift (y : CoverVertex v N) (w : V) (z : CoverVertex v N) : Prop :=
  ∃ (x : Coprod (stabilizer G v) (FreeGroup (Fin k))) (s : stabilizer G v) (i : Fin k),
    y = toCover v N x ∧ w = (coprodToGroup v h x * (s : G) * h i) • v ∧
      z = toCover v N (x * Coprod.inl s * Coprod.inr (FreeGroup.of i))

/-- The endpoint `z` of the lift starting at `y` of a walk with the remaining vertices `l`. -/
def IsWalkLift : List V → CoverVertex v N → CoverVertex v N → Prop
  | [], y, z => z = y
  | b :: l, y, z => ∃ y', IsEdgeLift v h N y b y' ∧ IsWalkLift l y' z

variable {v h N}

/-- Every vertex of the cover comes from a word. -/
lemma exists_toCover (y : CoverVertex v N) : ∃ x, y = toCover v N x := by
  induction y using QuotientGroup.induction_on with | _ q =>
  induction q using QuotientGroup.induction_on with | _ x =>
  exact ⟨x, rfl⟩

/-- Two words give one vertex when they differ by the stabiliser modulo the kernel. -/
lemma toCover_eq_toCover_iff {x x' : Coprod (stabilizer G v) (FreeGroup (Fin k))} :
    toCover v N x = toCover v N x' ↔ ∃ s : stabilizer G v, x⁻¹ * x' * (Coprod.inl s)⁻¹ ∈ N := by
  rw [toCover, toCover, QuotientGroup.eq, ← map_inv, ← map_mul, MonoidHom.mem_range]
  refine exists_congr fun s => ?_
  rw [eq_comm, MonoidHom.comp_apply, ← div_eq_one, ← map_div, div_eq_mul_inv,
    QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff]

/-- A factor of the stabiliser does not change the vertex. -/
lemma toCover_mul_inl (x : Coprod (stabilizer G v) (FreeGroup (Fin k))) (s : stabilizer G v) :
    toCover v N (x * Coprod.inl s) = toCover v N x :=
  toCover_eq_toCover_iff.2 ⟨s⁻¹, by simp [mul_assoc, N.one_mem]⟩

/-- The projection of the covering. -/
noncomputable def coverProj (_hN : N ≤ (coprodToGroup v h).ker) : CoverVertex v N → V :=
  fun y => coprodToGroup v h (exists_toCover y).choose • v

/-- The projection of the vertex of a word. -/
lemma coverProj_toCover (hN : N ≤ (coprodToGroup v h).ker)
    (x : Coprod (stabilizer G v) (FreeGroup (Fin k))) :
    coverProj hN (toCover v N x) = coprodToGroup v h x • v := by
  obtain ⟨s, hs⟩ := toCover_eq_toCover_iff.1 (exists_toCover (toCover v N x)).choose_spec
  rw [coverProj]
  set x' := (exists_toCover (toCover v N x)).choose
  have h1 : coprodToGroup v h x' = coprodToGroup v h x * (s : G) := by
    have := MonoidHom.mem_ker.1 (hN hs)
    simp only [map_mul, map_inv, Coprod.lift_apply_inl, Subgroup.coe_subtype] at this
    rw [mul_inv_eq_one, inv_mul_eq_iff_eq_mul] at this
    exact this
  rw [h1, mul_smul, mem_stabilizer_iff.1 s.2]

/-- A lifted edge ends over the end of the edge. -/
lemma IsEdgeLift.coverProj_eq (hN : N ≤ (coprodToGroup v h).ker) {y z : CoverVertex v N} {w : V}
    (H : IsEdgeLift v h N y w z) : coverProj hN z = w := by
  obtain ⟨x, s, i, -, rfl, rfl⟩ := H
  simp [coverProj_toCover, map_mul, mul_smul]

/-- Translates of lifted edges are lifts of the translates. -/
lemma IsEdgeLift.smul {y z : CoverVertex v N} {w : V} (H : IsEdgeLift v h N y w z)
    (x : Coprod (stabilizer G v) (FreeGroup (Fin k))) :
    IsEdgeLift v h N (QuotientGroup.mk' N x • y) (coprodToGroup v h x • w)
      (QuotientGroup.mk' N x • z) := by
  obtain ⟨x', s, i, rfl, rfl, rfl⟩ := H
  refine ⟨x * x', s, i, ?_, ?_, ?_⟩
  · simp [toCover]
  · simp [mul_smul]
  · simp [toCover, mul_assoc]

/-- Translates of lifted walks are lifts of the translates. -/
lemma IsWalkLift.smul : ∀ {l : List V} {y z : CoverVertex v N}, IsWalkLift v h N l y z →
    ∀ x : Coprod (stabilizer G v) (FreeGroup (Fin k)),
      IsWalkLift v h N (l.map (coprodToGroup v h x • ·)) (QuotientGroup.mk' N x • y)
        (QuotientGroup.mk' N x • z)
  | [], _, _, H, x => by simp only [List.map_nil, IsWalkLift] at H ⊢; rw [H]
  | _ :: _, _, _, ⟨y', he, hl⟩, x => ⟨_, he.smul x, hl.smul x⟩

/-- A walk from a translate of `v` lifts, with an explicit word. -/
lemma exists_lift_word {E : V → V → Prop} (hsmul : ∀ (g : G) a b, E a b → E (g • a) (g • b))
    (hrep : ∀ w, E v w → ∃ (s : stabilizer G v) (i : Fin k), w = ((s : G) * h i) • v) :
    ∀ (l : List V) (x : Coprod (stabilizer G v) (FreeGroup (Fin k))),
      List.IsChain E (coprodToGroup v h x • v :: l) →
      ∃ x', coprodToGroup v h x' • v =
          (coprodToGroup v h x • v :: l).getLast (List.cons_ne_nil _ _) ∧
        ∀ (N : Subgroup (Coprod (stabilizer G v) (FreeGroup (Fin k)))) [N.Normal],
          IsWalkLift v h N l (toCover v N x) (toCover v N x') := by
  intro l
  induction l with
  | nil => exact fun x _ => ⟨x, rfl, fun N _ => rfl⟩
  | cons b l ih =>
    intro x hc
    rw [List.isChain_cons_cons] at hc
    obtain ⟨s, i, hsi⟩ := hrep ((coprodToGroup v h x)⁻¹ • b)
      (by simpa [inv_smul_smul] using hsmul (coprodToGroup v h x)⁻¹ _ _ hc.1)
    rw [inv_smul_eq_iff] at hsi
    have hb : b = coprodToGroup v h (x * Coprod.inl s * Coprod.inr (FreeGroup.of i)) • v := by
      rw [hsi]; simp [mul_smul]
    obtain ⟨x', hx', hl⟩ := ih (x * Coprod.inl s * Coprod.inr (FreeGroup.of i))
      (by rw [← hb]; exact hc.2)
    refine ⟨x', ?_, fun N _ => ⟨_, ⟨x, s, i, rfl, ?_, rfl⟩, hl N⟩⟩
    · rw [hx', List.getLast_cons (List.cons_ne_nil b l)]
      simp only [← hb]
    · rw [hsi]; simp [mul_smul]

/-- The relators that an edge and its stabiliser impose make the lifts of edges unique. -/
lemma IsEdgeLift.unique (hN : N ≤ (coprodToGroup v h).ker)
    (hdist : ∀ (i j : Fin k) (s : stabilizer G v), (s : G) • h i • v = h j • v → i = j)
    (hedge : ∀ (i : Fin k) (a : stabilizer G v), (a : G) • h i • v = h i • v →
      toCover v N (Coprod.inl a * Coprod.inr (FreeGroup.of i)) =
        toCover v N (Coprod.inr (FreeGroup.of i)))
    {y z z' : CoverVertex v N} {w : V} (H : IsEdgeLift v h N y w z)
    (H' : IsEdgeLift v h N y w z') : z = z' := by
  obtain ⟨x, s, i, rfl, hw, rfl⟩ := H
  obtain ⟨x', s', j, hy, hw', rfl⟩ := H'
  obtain ⟨c, hc⟩ := toCover_eq_toCover_iff.1 hy
  have hπ : coprodToGroup v h x' = coprodToGroup v h x * (c : G) := by
    have := MonoidHom.mem_ker.1 (hN hc)
    simp only [map_mul, map_inv, Coprod.lift_apply_inl, Subgroup.coe_subtype] at this
    rw [mul_inv_eq_one, inv_mul_eq_iff_eq_mul] at this
    exact this
  have hij : ((s⁻¹ * c * s' : stabilizer G v) : G) • h j • v = h i • v := by
    rw [hw'] at hw
    simp only [hπ, mul_assoc, mul_smul] at hw
    have := (MulAction.injective (coprodToGroup v h x)) hw
    simp only [Subgroup.coe_mul, Subgroup.coe_inv, mul_smul, this, inv_smul_smul]
  obtain rfl := hdist j i _ hij
  have h1 := congrArg (QuotientGroup.mk' N (x * Coprod.inl s) • ·) (hedge j _ hij)
  simp only [toCover, MulAction.Quotient.smul_mk, smul_eq_mul, ← map_mul] at h1
  refine h1.symm.trans (congrArg QuotientGroup.mk ?_)
  have hc' : (QuotientGroup.mk' N x') = QuotientGroup.mk' N (x * Coprod.inl c) := by
    rw [eq_comm, QuotientGroup.mk'_eq_mk']
    refine ⟨(x * Coprod.inl c)⁻¹ * x', ?_, mul_inv_cancel_left _ _⟩
    rw [mul_inv_rev, mul_assoc]
    exact (Subgroup.Normal.mem_comm_iff inferInstance).1 hc
  simp only [map_mul, map_inv, hc']
  group

/-- The lift of an edge at a translate of a vertex of the covering can be reversed. -/
lemma IsEdgeLift.symm (hN : N ≤ (coprodToGroup v h).ker)
    (hinv : ∀ i, IsEdgeLift v h N (toCover v N (Coprod.inr (FreeGroup.of i))) v (toCover v N 1))
    {y z : CoverVertex v N} {w : V} (H : IsEdgeLift v h N y w z) :
    IsEdgeLift v h N z (coverProj hN y) y := by
  obtain ⟨x, s, i, rfl, rfl, rfl⟩ := H
  have := (hinv i).smul (x * Coprod.inl s)
  rw [coverProj_toCover]
  convert this using 1
  · simp [toCover, mul_assoc]
  · simp [mul_smul, mem_stabilizer_iff.1 s.2]
  · rw [toCover, MulAction.Quotient.smul_mk, smul_eq_mul, map_one, mul_one]
    exact (toCover_mul_inl x s).symm

/-- In a covering without monodromy the kernel is as small as possible. -/
lemma ker_le_of_section (hN : N ≤ (coprodToGroup v h).ker) {E : V → V → Prop}
    (hsmul : ∀ (g : G) a b, E a b → E (g • a) (g • b))
    (hconn : ∀ w, Relation.ReflTransGen E v w)
    (hi : ∀ i, E v (h i • v))
    (huniq : ∀ {y z z' : CoverVertex v N} {w : V}, IsEdgeLift v h N y w z →
      IsEdgeLift v h N y w z' → z = z')
    (σ : V → CoverVertex v N) (hσv : σ v = toCover v N 1)
    (hσ : ∀ a b, E a b → IsEdgeLift v h N (σ a) b (σ b)) :
    (coprodToGroup v h).ker ≤ N := by
  have key : ∀ x, σ (coprodToGroup v h x • v) = toCover v N x →
      ∀ w, σ (coprodToGroup v h x • w) = QuotientGroup.mk' N x • σ w := by
    intro x hx w
    induction hconn w with
    | refl => rw [hx, hσv]; simp [toCover]
    | tail _ hbc ih =>
      refine huniq ?_ ((hσ _ _ hbc).smul x)
      rw [← ih]
      exact hσ _ _ (hsmul _ _ _ hbc)
  have hall : ∀ x, σ (coprodToGroup v h x • v) = toCover v N x := by
    let S : Subgroup (Coprod (stabilizer G v) (FreeGroup (Fin k))) :=
      { carrier := {x | σ (coprodToGroup v h x • v) = toCover v N x}
        one_mem' := by simpa using hσv
        mul_mem' := by
          intro a b ha hb
          simp only [Set.mem_ofPred_eq] at ha hb ⊢
          rw [map_mul, mul_smul, key a ha, hb]
          simp [toCover]
        inv_mem' := by
          intro a ha
          simp only [Set.mem_ofPred_eq] at ha ⊢
          have h2 := key a ha ((coprodToGroup v h a)⁻¹ • v)
          rw [smul_inv_smul, hσv, ← inv_smul_eq_iff] at h2
          rw [map_inv, ← h2]
          simp [toCover] }
    suffices S = ⊤ from fun x => (this ▸ Subgroup.mem_top x : x ∈ S)
    rw [eq_top_iff, ← Coprod.range_inl_sup_range_inr, sup_le_iff]
    constructor
    · rintro _ ⟨s, rfl⟩
      change σ _ = _
      rw [Coprod.lift_apply_inl, Subgroup.coe_subtype, mem_stabilizer_iff.1 s.2, hσv,
        ← toCover_mul_inl 1 s, one_mul]
    · rw [MonoidHom.range_eq_map, ← FreeGroup.closure_range_of, MonoidHom.map_closure,
        Subgroup.closure_le]
      rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩
      change σ _ = _
      rw [Coprod.lift_apply_inr, FreeGroup.lift_apply_of]
      refine huniq (hσ v _ (hi i)) ⟨1, 1, i, hσv, by simp, by simp⟩
  intro x hx
  have h1 := hall x
  rw [MonoidHom.mem_ker.1 hx, one_smul, hσv] at h1
  obtain ⟨s, hs⟩ := toCover_eq_toCover_iff.1 h1
  rw [inv_one, one_mul] at hs
  have h2 : (s : G) = 1 := by
    have := MonoidHom.mem_ker.1 (hN hs)
    simpa [map_mul, MonoidHom.mem_ker.1 hx] using this
  obtain rfl : s = 1 := Subtype.ext h2
  simpa using hs

/-- An edge labelling that is trivial on the translates of the cells comes from transport along
the lifts. -/
lemma exists_section (hN : N ≤ (coprodToGroup v h).ker) {E : V → V → Prop}
    (hsymm : ∀ a b, E a b → E b a)
    (hsmul : ∀ (g : G) a b, E a b → E (g • a) (g • b))
    (hrep : ∀ w, E v w → ∃ (s : stabilizer G v) (i : Fin k), w = ((s : G) * h i) • v)
    (hsurj : Function.Surjective (coprodToGroup v h))
    (htrans : ∀ a : V, ∃ g : G, g • v = a)
    (huniq : ∀ {y z z' : CoverVertex v N} {w : V}, IsEdgeLift v h N y w z →
      IsEdgeLift v h N y w z' → z = z')
    (hrev : ∀ {y z : CoverVertex v N} {w : V}, IsEdgeLift v h N y w z →
      IsEdgeLift v h N z (coverProj hN y) y)
    {C : Set (V × List V)} (hCE : ∀ c ∈ C, List.IsChain E (c.1 :: c.2))
    (hC : ∀ c ∈ C, ∀ (g : G) (y : CoverVertex v N), coverProj hN y = g • c.1 →
      IsWalkLift v h N (c.2.map (g • ·)) y y)
    (hsc : ∀ (K : Type u) [Group K] (φ : V → V → K), (∀ a b, E a b → φ b a = (φ a b)⁻¹) →
      (∀ c ∈ C, ∀ g : G, walkProd φ ((g • c.1) :: c.2.map (g • ·)) = 1) →
      ∃ f : V → K, ∀ a b, E a b → f a * φ a b = f b) :
    ∃ σ : V → CoverVertex v N, σ v = toCover v N 1 ∧
      ∀ a b, E a b → IsEdgeLift v h N (σ a) b (σ b) := by
  classical
  -- the identification of every fibre with the fibre over `v`
  have hlift : ∀ a : V, ∃ x, coprodToGroup v h x • v = a := fun a => by
    obtain ⟨g, hg⟩ := htrans a
    obtain ⟨x, hx⟩ := hsurj g
    exact ⟨x, hx.symm ▸ hg⟩
  choose p hp using hlift
  let p₀ : V → Coprod (stabilizer G v) (FreeGroup (Fin k)) :=
    fun a => if a = v then 1 else p a
  have hp₀ : ∀ a, coprodToGroup v h (p₀ a) • v = a := by
    intro a
    by_cases ha : a = v
    · simp [p₀, ha]
    · simp [p₀, ha, hp]
  have hpv : p₀ v = 1 := by simp [p₀]
  let F := {y : CoverVertex v N // coverProj hN y = v}
  have hmove : ∀ (x : Coprod (stabilizer G v) (FreeGroup (Fin k))) (y : CoverVertex v N),
      coverProj hN (QuotientGroup.mk' N x • y) = coprodToGroup v h x • coverProj hN y := by
    intro x y
    obtain ⟨x', rfl⟩ := exists_toCover y
    rw [toCover, MulAction.Quotient.smul_mk, smul_eq_mul, ← map_mul, coverProj_toCover,
      ← toCover, coverProj_toCover, map_mul, mul_smul]
  let up : V → F → CoverVertex v N := fun a y => QuotientGroup.mk' N (p₀ a) • (y : CoverVertex v N)
  have hup : ∀ a y, coverProj hN (up a y) = a := fun a y => by
    rw [hmove, y.2, hp₀]
  have hdown : ∀ a (y : CoverVertex v N), coverProj hN y = a → ∃! z : F, up a z = y := by
    intro a y hy
    refine ⟨⟨QuotientGroup.mk' N (p₀ a)⁻¹ • y, ?_⟩, ?_, ?_⟩
    · rw [hmove, hy, map_inv, inv_smul_eq_iff, hp₀]
    · simp only [up, map_inv, smul_inv_smul]
    · rintro z rfl
      exact Subtype.ext (by simp [up, map_inv])
  -- existence of lifts
  have hex : ∀ a b, E a b → ∀ y : CoverVertex v N, coverProj hN y = a →
      ∃ z, IsEdgeLift v h N y b z ∧ coverProj hN z = b := by
    intro a b hab y hy
    obtain ⟨x, rfl⟩ := exists_toCover y
    rw [coverProj_toCover] at hy
    obtain ⟨s, i, hsi⟩ := hrep ((coprodToGroup v h x)⁻¹ • b) (by
      simpa [← hy, inv_smul_smul] using hsmul (coprodToGroup v h x)⁻¹ _ _ hab)
    rw [inv_smul_eq_iff] at hsi
    have hl : IsEdgeLift v h N (toCover v N x) b _ := ⟨x, s, i, rfl, by
      rw [hsi]; simp [mul_smul], rfl⟩
    exact ⟨_, hl, hl.coverProj_eq hN⟩
  have htr : ∀ a b, E a b → ∀ z : F, ∃ z' : F, IsEdgeLift v h N (up b z) a (up a z') := by
    intro a b hab z
    obtain ⟨y, hy, hya⟩ := hex b a (hsymm a b hab) (up b z) (hup b z)
    obtain ⟨z', hz', -⟩ := hdown a y hya
    exact ⟨z', hz'.symm ▸ hy⟩
  choose T hT using htr
  have hinj : ∀ a b, ∀ hab : E a b, ∀ z, T b a (hsymm a b hab) (T a b hab z) = z := by
    intro a b hab z
    have h1 := hrev (hT a b hab z)
    rw [hup] at h1
    have h2 := huniq h1 (hT b a (hsymm a b hab) (T a b hab z))
    obtain ⟨u, -, hu⟩ := hdown b (up b z) (hup b z)
    exact (hu _ h2.symm).trans (hu z rfl).symm
  let φ : V → V → Equiv.Perm F := fun a b =>
    if hab : E a b then
      ⟨T a b hab, T b a (hsymm a b hab), hinj a b hab, fun z => hinj b a (hsymm a b hab) z⟩
    else 1
  have hφ : ∀ a b, E a b → ∀ z, IsEdgeLift v h N (up b z) a (up a (φ a b z)) := by
    intro a b hab z
    simp only [φ, dif_pos hab]
    exact hT a b hab z
  have hφinv : ∀ a b, E a b → φ b a = (φ a b)⁻¹ := by
    intro a b hab
    simp only [φ, dif_pos hab, dif_pos (hsymm a b hab)]
    exact Equiv.ext fun z => rfl
  -- the lift of a walk and the product along it
  have hwalk : ∀ (l : List V) (a : V), List.IsChain E (a :: l) → ∀ (z : F) (y : CoverVertex v N),
      IsWalkLift v h N l (up a (walkProd φ (a :: l) z)) y →
        y = up ((a :: l).getLast (List.cons_ne_nil _ _)) z := by
    intro l
    induction l with
    | nil => intro a _ z y hy; simpa [walkProd, IsWalkLift] using hy
    | cons b l ih =>
      intro a hc z y hy
      rw [List.isChain_cons_cons] at hc
      obtain ⟨y', he, hl⟩ := hy
      have h1 := hφ a b hc.1 (walkProd φ (b :: l) z)
      have h2 := hrev h1
      rw [hup] at h2
      rw [walkProd, Equiv.Perm.mul_apply] at he
      rw [huniq he h2] at hl
      rw [ih b hc.2 z y hl, List.getLast_cons (List.cons_ne_nil b l)]
  have hcell : ∀ c ∈ C, ∀ g : G, walkProd φ ((g • c.1) :: c.2.map (g • ·)) = 1 := by
    intro c hc g
    refine Equiv.ext fun z => ?_
    have hch : List.IsChain E ((g • c.1) :: c.2.map (g • ·)) :=
      isChain_smul hsmul g (hCE c hc)
    set z' := walkProd φ ((g • c.1) :: c.2.map (g • ·)) z
    have h1 := hC c hc g (up (g • c.1) z') (hup _ _)
    have h2 := hwalk _ _ hch z _ h1
    have h3 := congrArg (coverProj hN) h2
    rw [hup, hup] at h3
    rw [← h3] at h2
    obtain ⟨u, -, hu⟩ := hdown (g • c.1) (up (g • c.1) z') (hup _ _)
    exact (hu z' rfl).trans (hu z h2.symm).symm
  obtain ⟨f, hf⟩ := hsc (Equiv.Perm F) φ hφinv hcell
  let z₀ : F := ⟨toCover v N 1, by simp [coverProj_toCover]⟩
  let σ₀ : V → F := fun a => (f a)⁻¹ (f v z₀)
  refine ⟨fun a => up a (σ₀ a), by simp [up, σ₀, hpv, z₀], fun a b hab => ?_⟩
  have h1 := hrev (hφ a b hab (σ₀ b))
  rw [hup] at h1
  convert h1 using 2
  simp [σ₀, ← hf a b hab, Equiv.Perm.mul_def, Equiv.Perm.inv_def]

/-- A group acting on a connected, simply connected complex with one orbit of vertices, finitely
many orbits of edges and of cells, and finitely generated edge stabilisers is obtained from a
vertex stabiliser by adjoining finitely many generators and finitely many relators. -/
theorem exists_coprod_freeGroup_of_simplyConnected (E : V → V → Prop)
    (hsymm : ∀ a b, E a b → E b a) (hsmul : ∀ (g : G) a b, E a b → E (g • a) (g • b))
    (v : V) (htrans : ∀ a : V, ∃ g : G, g • v = a) (hconn : ∀ w, Relation.ReflTransGen E v w)
    (W : Set V) (hW : W.Finite) (hWrep : ∀ w, E v w → ∃ w₀ ∈ W, ∃ s ∈ stabilizer G v, s • w₀ = w)
    (hfg : ∀ w, E v w → (stabilizer G v ⊓ stabilizer G w).FG)
    (C : Set (V × List V)) (hCfin : C.Finite) (hCE : ∀ c ∈ C, List.IsChain E (c.1 :: c.2))
    (hCclosed : ∀ c ∈ C, (c.1 :: c.2).getLast (List.cons_ne_nil _ _) = c.1)
    (hsc : ∀ (K : Type u) [Group K] (φ : V → V → K), (∀ a b, E a b → φ b a = (φ a b)⁻¹) →
      (∀ c ∈ C, ∀ g : G, walkProd φ ((g • c.1) :: c.2.map (g • ·)) = 1) →
      ∃ f : V → K, ∀ a b, E a b → f a * φ a b = f b) :
    ∃ (k : ℕ) (h : Fin k → G), Function.Surjective (coprodToGroup v h) ∧
      (coprodToGroup v h).ker.IsFinitelyNormallyGenerated := by
  classical
  -- one representative in each orbit of neighbours
  let O : Set (orbitRel.Quotient (stabilizer G v) V) := Quotient.mk'' '' {w ∈ W | E v w}
  have hO : O.Finite := (hW.subset fun w hw => hw.1).image _
  obtain ⟨k, e, hO'⟩ : ∃ (k : ℕ) (e : Fin k ↪ orbitRel.Quotient (stabilizer G v) V),
      Set.range e = O := by
    have : Finite O := hO
    obtain ⟨k, ⟨eq⟩⟩ := Finite.exists_equiv_fin O
    exact ⟨k, eq.symm.toEmbedding.trans (Function.Embedding.subtype _),
      (eq.symm.surjective.range_comp _).trans Subtype.range_coe⟩
  let r : Fin k → V := fun i => Quotient.out (e i)
  have hr : ∀ i, E v (r i) := by
    intro i
    obtain ⟨w, hw, hwi⟩ : e i ∈ O := hO' ▸ Set.mem_range_self i
    obtain ⟨s, hs⟩ : r i ∈ orbit (stabilizer G v) w :=
      Quotient.exact' ((Quotient.out_eq' (e i)).trans hwi.symm)
    rw [← hs]
    simpa [Subgroup.smul_def, mem_stabilizer_iff.1 s.2] using hsmul (s : G) v w hw.2
  choose h hh using fun i => htrans (r i)
  have hrep : ∀ w, E v w → ∃ (s : stabilizer G v) (i : Fin k), w = ((s : G) * h i) • v := by
    intro w hw
    obtain ⟨w₀, hw₀, s, hs, rfl⟩ := hWrep w hw
    have hw₀E : E v w₀ := by
      simpa [mem_stabilizer_iff.1 (inv_mem hs)] using hsmul s⁻¹ v (s • w₀) hw
    obtain ⟨i, hi⟩ : Quotient.mk'' w₀ ∈ Set.range e := hO'.symm ▸ ⟨w₀, ⟨hw₀, hw₀E⟩, rfl⟩
    obtain ⟨t, ht⟩ : w₀ ∈ orbit (stabilizer G v) (r i) :=
      Quotient.exact' (hi.symm.trans (Quotient.out_eq' (e i)).symm)
    exact ⟨⟨s, hs⟩ * t, i, by rw [mul_smul, hh, Subgroup.coe_mul, mul_smul, ← ht]; rfl⟩
  have hdist : ∀ (i j : Fin k) (s : stabilizer G v), (s : G) • h i • v = h j • v → i = j := by
    intro i j s hs
    rw [hh, hh] at hs
    refine e.injective ?_
    rw [← Quotient.out_eq' (e i), ← Quotient.out_eq' (e j)]
    exact Quotient.sound' (mem_orbit_symm.1 ⟨s, hs⟩)
  have hsurj : Function.Surjective (coprodToGroup v h) := by
    intro g
    have : ∀ w, ∃ x, coprodToGroup v h x • v = w := by
      intro w
      induction hconn w with
      | refl => exact ⟨1, by simp⟩
      | @tail b c _ hbc ih =>
        obtain ⟨x, rfl⟩ := ih
        obtain ⟨s, i, hsi⟩ := hrep ((coprodToGroup v h x)⁻¹ • c)
          (by simpa [inv_smul_smul] using hsmul (coprodToGroup v h x)⁻¹ _ _ hbc)
        rw [inv_smul_eq_iff] at hsi
        exact ⟨x * Coprod.inl s * Coprod.inr (FreeGroup.of i), by rw [hsi]; simp [mul_smul]⟩
    obtain ⟨x, hx⟩ := this (g • v)
    refine ⟨x * Coprod.inl ⟨(coprodToGroup v h x)⁻¹ * g, ?_⟩, by simp⟩
    rw [mem_stabilizer_iff, mul_smul, ← hx, inv_smul_smul]
  refine ⟨k, h, hsurj, ?_⟩
  -- the relators of the edge stabilisers
  choose A hA using fun i => hfg (r i) (hr i)
  have hAmem : ∀ i, ∀ a ∈ A i, a • v = v ∧ a • h i • v = h i • v := by
    intro i a ha
    have : a ∈ stabilizer G v ⊓ stabilizer G (r i) := hA i ▸ Subgroup.subset_closure ha
    rw [hh]
    simpa using this
  let relE : (Σ i, {a // a ∈ A i}) → Coprod (stabilizer G v) (FreeGroup (Fin k)) := fun q =>
    (Coprod.inr (FreeGroup.of q.1))⁻¹ *
      (Coprod.inl ⟨q.2.1, (hAmem q.1 q.2.1 q.2.2).1⟩ * Coprod.inr (FreeGroup.of q.1)) *
      (Coprod.inl ⟨(h q.1)⁻¹ * q.2.1 * h q.1, by
        rw [mem_stabilizer_iff, mul_smul, mul_smul, (hAmem q.1 q.2.1 q.2.2).2,
          inv_smul_smul]⟩)⁻¹
  -- the relators of the reversed edges
  have hback : ∀ i, ∃ (s : stabilizer G v) (j : Fin k), v = (h i * (s : G) * h j) • v := by
    intro i
    obtain ⟨s, j, hsj⟩ := hrep ((h i)⁻¹ • v) (by
      have h1 := hsmul (h i)⁻¹ _ _ (hsymm _ _ (hr i))
      rwa [← hh i, inv_smul_smul] at h1)
    exact ⟨s, j, by rw [inv_smul_eq_iff] at hsj; rw [mul_assoc, mul_smul]; exact hsj⟩
  choose sb jb hb using hback
  let relI : Fin k → Coprod (stabilizer G v) (FreeGroup (Fin k)) := fun i =>
    Coprod.inr (FreeGroup.of i) * Coprod.inl (sb i) * Coprod.inr (FreeGroup.of (jb i)) *
      (Coprod.inl ⟨h i * (sb i : G) * h (jb i), (hb i).symm⟩)⁻¹
  -- the relators of the cells
  have hcw : ∀ c : C, ∃ x₀ x, coprodToGroup v h x₀ • v = c.1.1 ∧
      coprodToGroup v h x • v = c.1.1 ∧
      ∀ (N : Subgroup (Coprod (stabilizer G v) (FreeGroup (Fin k)))) [N.Normal],
        IsWalkLift v h N c.1.2 (toCover v N x₀) (toCover v N x) := by
    rintro ⟨c, hc⟩
    obtain ⟨g, hg⟩ := htrans c.1
    obtain ⟨x₀, rfl⟩ := hsurj g
    obtain ⟨x, hx, hl⟩ := exists_lift_word hsmul hrep c.2 x₀ (by rw [hg]; exact hCE c hc)
    exact ⟨x₀, x, hg, by rw [hx]; simp only [hg]; exact hCclosed c hc, hl⟩
  choose cw cw' hcw₀ hcw₁ hcwl using hcw
  let relC : C → Coprod (stabilizer G v) (FreeGroup (Fin k)) := fun c =>
    (cw c)⁻¹ * cw' c * (Coprod.inl ⟨(coprodToGroup v h (cw c))⁻¹ * coprodToGroup v h (cw' c), by
      rw [mem_stabilizer_iff, mul_smul, hcw₁, ← hcw₀ c, inv_smul_smul]⟩)⁻¹
  let R : Set (Coprod (stabilizer G v) (FreeGroup (Fin k))) :=
    Set.range relE ∪ Set.range relI ∪ Set.range relC
  have : Finite C := hCfin
  refine ⟨R, ((Set.finite_range _).union (Set.finite_range _)).union (Set.finite_range _), ?_⟩
  set N := Subgroup.normalClosure R
  have hNker : N ≤ (coprodToGroup v h).ker := by
    refine Subgroup.normalClosure_le_normal ?_
    rintro _ ((⟨q, rfl⟩ | ⟨i, rfl⟩) | ⟨c, rfl⟩)
    all_goals simp [relE, relI, relC, mul_assoc]
  refine le_antisymm hNker ?_
  have hedge : ∀ (i : Fin k) (a : stabilizer G v), (a : G) • h i • v = h i • v →
      toCover v N (Coprod.inl a * Coprod.inr (FreeGroup.of i)) =
        toCover v N (Coprod.inr (FreeGroup.of i)) := by
    intro i a ha
    let T : Subgroup G :=
      (((stabImage v N).comap (MulAut.conj
        (QuotientGroup.mk' N (Coprod.inr (FreeGroup.of i)))⁻¹).toMonoidHom).comap
        ((QuotientGroup.mk' N).comp Coprod.inl)).map (stabilizer G v).subtype
    have hT : stabilizer G v ⊓ stabilizer G (r i) ≤ T := by
      rw [← hA i, Subgroup.closure_le]
      intro b hb'
      refine ⟨⟨b, (hAmem i b hb').1⟩, ?_, rfl⟩
      simp only [Subgroup.coe_comap, Set.mem_preimage, SetLike.mem_coe, MonoidHom.mem_range,
        MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulAut.conj_apply]
      refine ⟨⟨(h i)⁻¹ * b * h i, by
        rw [mem_stabilizer_iff, mul_smul, mul_smul, (hAmem i b hb').2, inv_smul_smul]⟩, ?_⟩
      have key : QuotientGroup.mk' N (relE ⟨i, b, hb'⟩) = 1 :=
        (QuotientGroup.eq_one_iff _).2
          (Subgroup.subset_normalClosure (Or.inl (Or.inl ⟨⟨i, b, hb'⟩, rfl⟩)))
      simp only [relE, map_mul, map_inv, mul_inv_eq_one] at key
      exact key.symm.trans (by group)
    obtain ⟨a', ha', haa'⟩ := hT (show (a : G) ∈ stabilizer G v ⊓ stabilizer G (r i) from
      ⟨a.2, by rw [← hh]; exact ha⟩)
    obtain rfl : a' = a := Subtype.ext haa'
    obtain ⟨c, hc⟩ := ha'
    simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulAut.conj_apply] at hc
    rw [toCover, toCover, eq_comm, QuotientGroup.eq, map_mul, ← mul_assoc]
    exact ⟨c, hc⟩
  have hinv : ∀ i, IsEdgeLift v h N (toCover v N (Coprod.inr (FreeGroup.of i))) v
      (toCover v N 1) := by
    intro i
    refine ⟨_, sb i, jb i, rfl, by simpa using hb i, ?_⟩
    refine toCover_eq_toCover_iff.2 ⟨⟨_, (hb i).symm⟩, ?_⟩
    rw [inv_one, one_mul]
    exact Subgroup.subset_normalClosure (Or.inl (Or.inr ⟨i, rfl⟩))
  have huniq : ∀ {y z z' : CoverVertex v N} {w : V}, IsEdgeLift v h N y w z →
      IsEdgeLift v h N y w z' → z = z' := fun H H' => H.unique hNker hdist hedge H'
  have hwuniq : ∀ {l : List V} {y z z' : CoverVertex v N}, IsWalkLift v h N l y z →
      IsWalkLift v h N l y z' → z = z' := by
    intro l
    induction l with
    | nil => intro y z z' H H'; exact H.trans H'.symm
    | cons b l ih =>
      rintro y z z' ⟨_, he, hl⟩ ⟨_, he', hl'⟩
      rw [huniq he he'] at hl
      exact ih hl hl'
  have hC : ∀ c ∈ C, ∀ (g : G) (y : CoverVertex v N), coverProj hNker y = g • c.1 →
      IsWalkLift v h N (c.2.map (g • ·)) y y := by
    intro c hc g y hy
    have h1 : toCover v N (cw ⟨c, hc⟩) = toCover v N (cw' ⟨c, hc⟩) :=
      toCover_eq_toCover_iff.2 ⟨_, Subgroup.subset_normalClosure (Or.inr ⟨⟨c, hc⟩, rfl⟩)⟩
    have h2 := hcwl ⟨c, hc⟩ N
    rw [← h1] at h2
    obtain ⟨x, rfl⟩ := exists_toCover y
    rw [coverProj_toCover] at hy
    have h0 : coprodToGroup v h (cw ⟨c, hc⟩) • v = c.1 := hcw₀ ⟨c, hc⟩
    let t : stabilizer G v :=
      ⟨(coprodToGroup v h x)⁻¹ * g * coprodToGroup v h (cw ⟨c, hc⟩), by
        rw [mem_stabilizer_iff, mul_smul, mul_smul, h0, inv_smul_eq_iff, hy]⟩
    have h3 := h2.smul (x * Coprod.inl t * (cw ⟨c, hc⟩)⁻¹)
    have e1 : coprodToGroup v h (x * Coprod.inl t * (cw ⟨c, hc⟩)⁻¹) = g := by
      simp [t, mul_assoc]
    rw [e1] at h3
    have e2 : QuotientGroup.mk' N (x * Coprod.inl t * (cw ⟨c, hc⟩)⁻¹) •
        toCover v N (cw ⟨c, hc⟩) = toCover v N x := by
      rw [toCover, MulAction.Quotient.smul_mk, smul_eq_mul, ← map_mul, inv_mul_cancel_right]
      exact toCover_mul_inl x t
    rwa [e2] at h3
  obtain ⟨σ, hσv, hσ⟩ := exists_section hNker hsymm hsmul hrep hsurj htrans huniq
    (fun H => H.symm hNker hinv) hCE hC hsc
  exact ker_le_of_section hNker hsmul hconn (fun i => hh i ▸ hr i) huniq σ hσv hσ

end MulAction
