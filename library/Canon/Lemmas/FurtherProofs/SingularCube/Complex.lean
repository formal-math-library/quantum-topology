/-
The exact complex of a cube.
-/
import Canon.Lemmas.FurtherProofs.SingularCube.AlongEmbeddings
import Canon.Lemmas.FurtherProofs.SingularCube.Families
import Canon.Lemmas.FurtherProofs.SingularCube.Lines
import Canon.Lemmas.FurtherProofs.SingularCube.Triangle

/-!
# The exact complex of a cube

The changes between two vertices of a cube are events.  Let a matrix be given for each pair of
vertices, and let its boundary be the sum of the products over the vertices in between, with signs,
except that there is one more term if one coordinate changes by three.  If these terms are
isomorphisms of homologies, then the matrices are a complex after a change of signs, and its lines
have no homology.

## Main definitions

* `FurtherProofs.SingularCube.changes v u`: the changes between two vertices.
* `FurtherProofs.SingularCube.tower m k`: the vertices over a corner.
* `FurtherProofs.SingularCube.embed`: the vertices of the small cube in the large one.

## Main results

* `FurtherProofs.SingularCube.isCut_changes`: the changes between three vertices.
* `FurtherProofs.SingularCube.exists_isExactOn`: **the exact complex**.
-/

open Module Finset

noncomputable section

namespace FurtherProofs.SingularCube

variable {N m : ℕ}

/-- The changes from the pictures `v` to the pictures `u`: the ball `i` changes from the picture
`j + 1` to the picture `j`. -/
def changes (v u : Fin N → Fin (m + 1)) : Finset (Fin N × Fin m) :=
  univ.filter fun x => (u x.1 : ℕ) ≤ x.2 ∧ (x.2 : ℕ) < v x.1

theorem mem_changes {v u : Fin N → Fin (m + 1)} {x : Fin N × Fin m} :
    x ∈ changes v u ↔ (u x.1 : ℕ) ≤ x.2 ∧ (x.2 : ℕ) < v x.1 := by simp [changes]

theorem changes_nonempty {v u : Fin N → Fin (m + 1)} (h : u < v) : (changes v u).Nonempty := by
  obtain ⟨-, i, hi⟩ := Pi.lt_def.1 h
  have h1 : (u i : ℕ) < v i := hi
  exact ⟨(i, ⟨u i, by omega⟩), mem_changes.2 ⟨le_rfl, h1⟩⟩

/-- **The changes between three vertices.** -/
theorem isCut_changes {v w u : Fin N → Fin (m + 1)} (huw : u < w) (hwv : w < v) :
    IsCut (changes v w) (changes w u) (changes v u) where
  nonempty_left := changes_nonempty hwv
  nonempty_right := changes_nonempty huw
  disjoint := disjoint_left.2 fun x hx hx' => by
    rw [mem_changes] at hx hx'
    omega
  union_eq := by
    ext x
    have h1 : (u x.1 : ℕ) ≤ w x.1 := huw.le x.1
    have h2 : (w x.1 : ℕ) ≤ v x.1 := hwv.le x.1
    rw [mem_union, mem_changes, mem_changes, mem_changes]
    omega

theorem sum_eq_add_card_changes {v u : Fin N → Fin (m + 1)} (h : u ≤ v) :
    ∑ i, (v i : ℕ) = ∑ i, (u i : ℕ) + (changes v u).card := by
  rw [card_eq_sum_card_fiberwise (f := Prod.fst) (t := univ) fun _ _ => mem_univ _,
    ← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [card_nbij (t := Ico (u i : ℕ) (v i)) (fun x => (x.2 : ℕ)), Nat.card_Ico,
    Nat.add_sub_cancel' (h i)]
  · rintro ⟨k, j⟩ hx
    obtain ⟨h1, rfl⟩ := mem_filter.1 hx
    exact mem_Ico.2 (mem_changes.1 h1)
  · rintro ⟨k, j⟩ hx ⟨k', j'⟩ hx' h
    exact Prod.ext ((mem_filter.1 hx).2.trans (mem_filter.1 hx').2.symm) (Fin.ext h)
  · intro j hj
    have h1 := mem_Ico.1 hj
    exact ⟨(i, ⟨j, by omega⟩), mem_filter.2 ⟨mem_changes.2 h1, rfl⟩, rfl⟩

/-- **The tower** over a corner: the points whose coordinates before `k` are `0` or `1` and whose
coordinates after `k` are `2`. -/
def tower (m : ℕ) (k : Fin N) : Finset (Fin N → Fin (m + 1)) :=
  univ.filter fun v => (∀ i < k, (v i : ℕ) ≤ 1) ∧ ∀ i, k < i → (v i : ℕ) = 2

/-- The points of the cube `{0, 1, 2}^N` as points of `{0, …, 5}^N`. -/
def embed (v : Fin N → Fin 3) : Fin N → Fin 6 := fun i => Fin.castLE (by norm_num) (v i)

private theorem sign_smul_smul {A : Type*} [AddCommGroup A] (s : ℤˣ) (x : A) :
    (s : ℤ) • (s : ℤ) • x = x := by
  rw [smul_smul, ← Units.val_mul, Int.units_mul_self, Units.val_one, one_smul]

/-- Signs do not matter. -/
theorem IsHomologyIso.sign_smul {A B : Type*} [AddCommGroup A] [AddCommGroup B] {d : A →+ A}
    {d' : B →+ B} {ψ : A →+ B} (h : IsHomologyIso d d' ψ) (s s' t : ℤˣ) :
    IsHomologyIso ((s : ℤ) • d) ((s' : ℤ) • d') ((t : ℤ) • ψ) := by
  refine ⟨fun a b ha hb => ?_, fun b hb => ?_⟩ <;>
    simp only [AddMonoidHom.smul_apply] at *
  · obtain ⟨a', rfl⟩ := h.1 a ((t : ℤ) • (s' : ℤ) • b)
      (by rw [← sign_smul_smul s (d a), ha, smul_zero])
      (by rw [map_zsmul, map_zsmul, hb, sign_smul_smul])
    exact ⟨(s : ℤ) • a', by rw [map_zsmul, sign_smul_smul]⟩
  · obtain ⟨a, b', ha, h3⟩ := h.2 ((t : ℤ) • b)
      (by rw [map_zsmul, ← sign_smul_smul s' (d' b), hb, smul_zero, smul_zero])
    refine ⟨a, (s' : ℤ) • (t : ℤ) • b', by rw [ha, smul_zero], ?_⟩
    rw [map_zsmul, map_zsmul, sign_smul_smul, ← smul_add, h3, sign_smul_smul]

/-- Homotopies do not matter. -/
private theorem IsHomologyIso.of_homotopy {A B : Type*} [AddCommGroup A] [AddCommGroup B]
    {d : A →+ A} {d' : B →+ B} {ψ φ : A →+ B} (h : IsHomologyIso d d' ψ) (j : A →+ B)
    (hφ : ∀ a, d' (j a) + φ a + j (d a) = ψ a) : IsHomologyIso d d' φ := by
  refine ⟨fun a b ha hb => h.1 a (b + j a) ha ?_, fun b hb => ?_⟩
  · rw [← hφ, ha, map_zero, add_zero, map_add, hb, add_comm]
  · obtain ⟨a, b', ha, rfl⟩ := h.2 b hb
    refine ⟨a, b' + j a, ha, ?_⟩
    rw [← hφ, ha, map_zero, add_zero, map_add]
    abel

/-- Products of maps which go down are sums over the elements in between. -/
private theorem sum_comp_apply {V ι : Type*} [Fintype V] [PartialOrder V] {M : V → Type*}
    [∀ v, AddCommGroup (M v)] {F : ∀ v u, M v →+ M u} (hF : ∀ v u, ¬u ≤ v → F v u = 0) {e : ι → V}
    {S : Finset ι} (he : Set.InjOn e S) {v u : V} (h : ∀ w, u ≤ w → w ≤ v → ∃ i ∈ S, e i = w)
    (x : M v) : (∑ w, (F w u).comp (F v w)) x = ∑ i ∈ S, F (e i) u (F v (e i) x) := by
  classical
  rw [AddMonoidHom.finsetSum_apply, ← sum_image (g := e) (f := fun w => F w u (F v w x)) he]
  refine (sum_subset (subset_univ _) fun w _ hw => ?_).symm
  by_cases h1 : w ≤ v
  · by_cases h2 : u ≤ w
    · exact absurd (mem_image.2 (h w h2 h1)) hw
    · rw [hF w u h2]
      rfl
  · rw [hF v w h1]
    exact map_zero (F w u)

/-- Maps which go down are a complex on a convex set if the sums of all products are zero. -/
private theorem isComplexOn_of_sum_eq_zero {V : Type*} [Fintype V] [PartialOrder V] {M : V → Type*}
    [∀ v, AddCommGroup (M v)] {F : ∀ v u, M v →+ M u} (hF : ∀ v u, ¬u ≤ v → F v u = 0)
    {S : Finset V} (hS : ∀ v ∈ S, ∀ u ∈ S, ∀ w, u ≤ w → w ≤ v → w ∈ S)
    (h : ∀ v ∈ S, ∀ u ∈ S, u ≤ v → ∑ w, (F w u).comp (F v w) = 0) : IsComplexOn F S := by
  intro v hv u hu x
  by_cases huv : u ≤ v
  · exact (sum_comp_apply hF (e := id) Function.injective_id.injOn
      (fun w h1 h2 => ⟨w, hS v hv u hu w h1 h2, rfl⟩) x).symm.trans
        (DFunLike.congr_fun (h v hv u hu huv) x)
  · refine sum_eq_zero fun w _ => ?_
    by_cases hwv : w ≤ v
    · rw [hF w u fun h => huv (h.trans hwv)]
      rfl
    · rw [hF v w hwv]
      exact map_zero (F w u)

/-- Three places of a complex have no homology if they are the lower half of a chain and the sums of
products at the distance three are isomorphisms of homologies. -/
private theorem isExactOn_chain {V : Type*} [Fintype V] [DecidableEq V] [PartialOrder V]
    {M : V → Type*} [∀ v, AddCommGroup (M v)] {F : ∀ v u, M v →+ M u}
    (hF : ∀ v u, ¬u ≤ v → F v u = 0) {x : Fin 6 → V} (hx : StrictMono x)
    (hx' : ∀ p q w, x q ≤ w → w ≤ x p → ∃ r, x r = w)
    (h2 : ∀ q p : Fin 6, q ≤ p → (p : ℕ) ≤ q + 2 → ∑ w, (F w (x q)).comp (F (x p) w) = 0)
    (h3 : ∀ q p : Fin 6, (p : ℕ) = q + 3 → IsHomologyIso (F (x p) (x p)) (F (x q) (x q))
      (∑ w, (F w (x q)).comp (F (x p) w))) : IsExactOn F {x 2, x 1, x 0} := by
  have h4 (q p : Fin 6) (y : M (x p)) : (∑ w, (F w (x q)).comp (F (x p) w)) y =
      ∑ r ∈ Icc q p, F (x r) (x q) (F (x p) (x r) y) :=
    sum_comp_apply hF hx.injective.injOn (fun w h h' => by
      obtain ⟨r, rfl⟩ := hx' p q w h h'
      exact ⟨r, mem_Icc.2 ⟨hx.le_iff_le.1 h, hx.le_iff_le.1 h'⟩, rfl⟩) y
  have f1 (q p : Fin 6) (hp : (p : ℕ) = q + 1) (y : M (x p)) :
      F (x q) (x q) (F (x p) (x q) y) + F (x p) (x q) (F (x p) (x p) y) = 0 := by
    have h5 : Icc q p = {q, p} := by
      ext r
      simp only [mem_Icc, mem_insert, mem_singleton, Fin.le_def, Fin.ext_iff]
      omega
    have h6 := h4 q p y
    rw [h2 q p (Fin.le_def.2 (by omega)) (by omega), h5, sum_pair (by rintro rfl; omega)] at h6
    exact h6.symm
  have f2 (q r p : Fin 6) (hr : (r : ℕ) = q + 1) (hp : (p : ℕ) = q + 2) (y : M (x p)) :
      F (x q) (x q) (F (x p) (x q) y) + F (x r) (x q) (F (x p) (x r) y) +
        F (x p) (x q) (F (x p) (x p) y) = 0 := by
    have h5 : Icc q p = {q, r, p} := by
      ext r
      simp only [mem_Icc, mem_insert, mem_singleton, Fin.le_def, Fin.ext_iff]
      omega
    have h6 := h4 q p y
    rw [h2 q p (Fin.le_def.2 (by omega)) (by omega), h5, sum_triple (by rintro rfl; omega)
      (by rintro rfl; omega) (by rintro rfl; omega)] at h6
    exact h6.symm
  have f3 (q r t p : Fin 6) (hr : (r : ℕ) = q + 1) (ht : (t : ℕ) = q + 2) (hp : (p : ℕ) = q + 3) :
      IsHomologyIso (F (x p) (x p)) (F (x q) (x q))
        ((F (x r) (x q)).comp (F (x p) (x r)) + (F (x t) (x q)).comp (F (x p) (x t))) := by
    refine (h3 q p hp).of_homotopy (F (x p) (x q)) fun y => ?_
    have h5 : Icc q p = insert q {r, t, p} := by
      ext r
      simp only [mem_Icc, mem_insert, mem_singleton, Fin.le_def, Fin.ext_iff]
      omega
    rw [h4, h5, sum_insert (by simp only [mem_insert, mem_singleton, Fin.ext_iff]; omega),
      sum_triple (by rintro rfl; omega) (by rintro rfl; omega) (by rintro rfl; omega)]
    simp only [AddMonoidHom.add_apply, AddMonoidHom.comp_apply, add_assoc]
  have h5 {q p : Fin 6} (h : q < p) : F (x q) (x p) = 0 :=
    hF _ _ fun h' => h.not_ge (hx.le_iff_le.1 h')
  refine isExactOn_triple (hx.injective.ne (by decide)) (hx.injective.ne (by decide))
    (hx.injective.ne (by decide)) (h5 (by decide)) (h5 (by decide)) (h5 (by decide)) ?_
    (f1 2 3 rfl) (f1 3 4 rfl) (f1 4 5 rfl) (f2 1 2 3 rfl rfl) (f2 2 3 4 rfl rfl) (f2 3 4 5 rfl rfl)
    (f3 0 1 2 3 rfl rfl rfl) (f3 1 2 3 4 rfl rfl rfl) (f3 2 3 4 5 rfl rfl rfl)
  have h6 {v : V} : v ∈ ({x 2, x 1, x 0} : Finset V) ↔ ∃ p : Fin 6, (p : ℕ) ≤ 2 ∧ x p = v := by
    simp only [mem_insert, mem_singleton]
    constructor
    · rintro (rfl | rfl | rfl)
      exacts [⟨2, le_rfl, rfl⟩, ⟨1, one_le_two, rfl⟩, ⟨0, zero_le_two, rfl⟩]
    · rintro ⟨p, hp, rfl⟩
      have h7 : p = 2 ∨ p = 1 ∨ p = 0 := by omega
      exact h7.imp (congrArg x) (.imp (congrArg x) (congrArg x))
  refine isComplexOn_of_sum_eq_zero hF (fun v hv u hu w h h' => ?_) fun v hv u hu huv => ?_ <;>
    obtain ⟨p, hp, rfl⟩ := h6.1 hv <;> obtain ⟨q, hq, rfl⟩ := h6.1 hu
  · obtain ⟨r, rfl⟩ := hx' p q w h h'
    exact h6.2 ⟨r, (Fin.le_def.1 (hx.le_iff_le.1 h')).trans hp, rfl⟩
  · exact h2 q p (hx.le_iff_le.1 huv) (hp.trans (Nat.le_add_left _ _))

theorem mem_corner_union_of_le {k : Fin N} {v w u : Fin N → Fin 3}
    (hv : v ∈ corner N k ∪ corner N (k + 1)) (hu : u ∈ corner N k ∪ corner N (k + 1)) (huw : u ≤ w)
    (hwv : w ≤ v) : w ∈ corner N k ∪ corner N (k + 1) := by
  rw [mem_corner_union] at hv hu ⊢
  intro i hi
  have h1 := hv i hi
  have h2 := hu i hi
  have h3 := huw i
  have h4 := hwv i
  constructor
  · exact fun h => h1.1 (le_antisymm (Fin.le_last _) (h ▸ h4))
  · exact fun h => le_antisymm (Fin.le_last _) (h2.2 h ▸ h3)

theorem embed_mem_tower {k : Fin N} {v : Fin N → Fin 3} (hv : v ∈ corner N k ∪ corner N (k + 1)) :
    embed v ∈ tower 5 k := by
  rw [mem_corner_union] at hv
  refine mem_filter.2 ⟨mem_univ _, fun i hi => ?_, fun i hi => ?_⟩
  · have h1 : v i ≠ 2 := fun h => hi.not_ge ((hv i hi.ne).1 h)
    have h2 := Fin.val_ne_of_ne h1
    exact Nat.le_of_lt_succ ((Nat.lt_succ_iff.1 (v i).2).lt_of_ne h2)
  · exact congrArg Fin.val ((hv i hi.ne').2 hi.le)

theorem injective_embed : Function.Injective (embed (N := N)) := fun _ _ h =>
  funext fun i => Fin.castLE_injective _ (congrFun h i)

open Classical in
/-- **The exact complex of a cube.**  Let matrices `K v u` be given for the pairs of vertices
`u < v`.  If the boundary of each of them is the sum of the products over the vertices in between,
with coherent signs, and of a matrix `D v u` if one coordinate changes by three, and if the matrices
`D v u` are isomorphisms of homologies, then the matrices and the differentials `d` are a complex
after a change of signs, and its lines have no homology.  The given signs determine the changed
signs `s` up to signs of the vertices. -/
theorem exists_isExactOn {G : (Fin N → Fin 6) → Type*} [∀ v, Fintype (G v)] [Nonempty (G 0)]
    {d : ∀ v, G v → G v → ℤ} (hd : ∀ v x y, ∑ s, d v x s * d v s y = 0)
    (K : ∀ v u, G v → G u → ℤ) {θ : (Fin N → Fin 6) → (Fin N → Fin 6) → (Fin N → Fin 6) → ℤˣ}
    (hθ : ∀ ⦃v w w' u⦄, Nonempty (G v) → Nonempty (G w) → Nonempty (G w') → Nonempty (G u) →
      u < w' → w' < w → w < v → θ v w u * θ w w' u = θ v w' u * θ v w w') (b : ℤˣ)
    (D : ∀ v u, G v → G u → ℤ)
    (hK : ∀ k : Fin N, ∀ v ∈ tower 5 k, ∀ u ∈ tower 5 k, u < v →
      (v k : ℕ) ≤ u k + 2 ∨ (v k : ℕ) = u k + 3 ∧ (∀ i ≠ k, v i = u i) → ∀ x y,
        let n := finrank ℝ (Times (changes v u))
        ∑ w : {w // u < w ∧ w < v}, (isCut_changes w.2.1 w.2.2).sign *
            (θ v w u * ∑ s, K v w x s * K w u s y) =
          b * (-1) ^ n * (∑ s, d v x s * K v u s y + (-1) ^ (n + 1) * ∑ s, K v u x s * d u s y) +
            if (v k : ℕ) = u k + 3 then D v u x y else 0)
    (hD : ∀ k : Fin N, ∀ v ∈ tower 5 k, ∀ u ∈ tower 5 k, (v k : ℕ) = u k + 3 →
      (∀ i ≠ k, v i = u i) → IsHomologyIso (ofMatrix (d v)) (ofMatrix (d u)) (ofMatrix (D v u))) :
    ∃ (f : ∀ v u : Fin N → Fin 3, (G (embed v) →₀ ℤ) →+ (G (embed u) →₀ ℤ))
      (s : (Fin N → Fin 3) → (Fin N → Fin 3) → ℤˣ),
      (∀ v, f v v = (-1 : ℤ) ^ (∑ k, (v k : ℕ)) • ofMatrix (d (embed v))) ∧
      (∀ v u, ¬u ≤ v → f v u = 0) ∧
      (∀ v u, u < v → f v u = (s v u : ℤ) • ofMatrix (K (embed v) (embed u))) ∧
      (∀ ⦃v w u⦄ (h : embed u < embed w) (h' : embed w < embed v), Nonempty (G (embed v)) →
        Nonempty (G (embed w)) → Nonempty (G (embed u)) → (s v w * s w u * s v u : ℤ) =
          (-1) ^ (∑ k, (u k : ℕ)) * b * θ (embed v) (embed w) (embed u) *
            (isCut_changes h h').sign) ∧
      (∀ k : Fin N, IsComplexOn f (corner N k ∪ corner N (k + 1))) ∧
      ∀ k : Fin N, ∀ v ∈ corner N k, IsExactOn f (line k v) := by
  obtain ⟨c, hc, hcθ⟩ := exists_forall_mul_eq (V := Fin N → Fin 6) (V₀ := {v | Nonempty (G v)})
    ‹Nonempty (G 0)› θ fun v w w' u hv hw hw' hu => hθ hv hw hw' hu
  obtain ⟨F, s, h1, h2, h3, hs, h4, h5⟩ := exists_sum_comp_eq_of_isCut (C := changes)
    (fun _ _ _ h h' => isCut_changes h h') (r := fun v => ∑ k, (v k : ℕ))
    (fun v u h => ⟨changes_nonempty h, sum_eq_add_card_changes h.le⟩) hd K (θ := c)
    (fun v w w' u _ _ _ => hc v w w' u) b
  have h6 {k : Fin N} {v u : Fin N → Fin 6} (hv : v ∈ tower 5 k) (hu : u ∈ tower 5 k) (huv : u < v)
      (h : (v k : ℕ) ≤ u k + 2 ∨ (v k : ℕ) = u k + 3 ∧ (∀ i ≠ k, v i = u i)) :
      ∃ s : ℤˣ, ∑ w, (F w u).comp (F v w) =
        (s : ℤ) • ofMatrix fun x y => if (v k : ℕ) = u k + 3 then D v u x y else 0 :=
    h5 v u huv _ fun x y => (sum_congr rfl fun w _ => by
      rcases isEmpty_or_nonempty (G w) with hw | hw
      · simp
      · rw [hcθ ⟨x⟩ hw ⟨y⟩ w.2.1 w.2.2]).trans (hK k v hv u hu huv h x y)
  have h7 {k : Fin N} {v u : Fin N → Fin 6} (hv : v ∈ tower 5 k) (hu : u ∈ tower 5 k)
      (huv : u ≤ v) (h : (v k : ℕ) ≤ u k + 2) : ∑ w, (F w u).comp (F v w) = 0 := by
    rcases huv.eq_or_lt with rfl | huv
    · exact h4 u
    · obtain ⟨s, hs⟩ := h6 hv hu huv (.inl h)
      have h8 : (ofMatrix fun (_ : G v) (_ : G u) => 0) = 0 := by
        ext
        simp [ofMatrix_apply]
      simp only [hs, if_neg (show ¬(v k : ℕ) = u k + 3 by omega), h8, smul_zero]
  refine ⟨fun v u => F (embed v) (embed u), fun v u => s (embed v) (embed u), fun v => h1 _,
    fun v u h => h2 _ _ h, fun v u h => h3 _ _ (lt_of_le_of_ne h.le fun h' =>
      h.ne (injective_embed h')), fun v w u h h' hv hw hu => ?_, fun k => ?_, fun k v hv => ?_⟩
  · rw [← hcθ hv hw hu h h']
    exact hs h h'
  · have h8 : IsComplexOn F ((corner N k ∪ corner N (k + 1)).map ⟨embed, injective_embed⟩) := by
      refine isComplexOn_of_sum_eq_zero h2 (fun v' hv u' hu w h h' => ?_)
        (fun v' hv u' hu huv => ?_) <;>
        obtain ⟨v, hv1, rfl⟩ := mem_map.1 hv <;> obtain ⟨u, hu1, rfl⟩ := mem_map.1 hu
      · have h8 (i : Fin N) : (w i : ℕ) < 3 := (show (w i : ℕ) ≤ v i from h' i).trans_lt (v i).2
        exact mem_map.2 ⟨fun i => ⟨w i, h8 i⟩, mem_corner_union_of_le hv1 hu1 h h', rfl⟩
      · exact h7 (embed_mem_tower hv1) (embed_mem_tower hu1) huv
          ((Nat.le_of_lt_succ (v k).2).trans (Nat.le_add_left _ _))
    intro v hv u hu x
    exact (sum_map _ _ _).symm.trans (h8 _ (mem_map_of_mem _ hv) _ (mem_map_of_mem _ hu) x)
  · have hx : StrictMono fun p => Function.update (embed v) k p :=
      fun p q h => update_lt_update_iff.2 h
    have h8 (p : Fin 6) : Function.update (embed v) k p ∈ tower 5 k := by
      have h9 := mem_filter.1 (embed_mem_tower (mem_union_left _ hv))
      refine mem_filter.2 ⟨mem_univ _, fun i hi => ?_, fun i hi => ?_⟩
      · rw [Function.update_of_ne hi.ne]
        exact h9.2.1 i hi
      · rw [Function.update_of_ne hi.ne']
        exact h9.2.2 i hi
    have h9 : (line k v).map ⟨embed, injective_embed⟩ = {Function.update (embed v) k 2,
        Function.update (embed v) k 1, Function.update (embed v) k 0} := by
      have h9 (p : Fin 3) : embed (Function.update v k p) =
          Function.update (embed v) k (Fin.castLE (by norm_num) p) := funext fun i => by
        by_cases h : i = k
        · subst h
          simp [embed]
        · simp [embed, h]
      have h10 : line k v =
          {Function.update v k 2, Function.update v k 1, Function.update v k 0} := by
        ext w
        have h10 : w k = 2 ∨ w k = 1 ∨ w k = 0 := by omega
        simp only [line, mem_filter, mem_univ, true_and, mem_insert, mem_singleton,
          Function.eq_update_iff]
        tauto
      rw [h10, map_insert, map_insert, map_singleton]
      exact congrArg₂ insert (h9 2) (congrArg₂ insert (h9 1) (congrArg _ (h9 0)))
    refine isExactOn_comp ⟨embed, injective_embed⟩ ?_
    rw [h9]
    refine isExactOn_chain h2 hx (fun p q w h h' => ⟨w k, funext fun i => ?_⟩)
      (fun q p hqp h => h7 (h8 p) (h8 q) (hx.monotone hqp) ?_) fun q p h => ?_
    · by_cases hi : i = k
      · subst hi
        exact Function.update_self _ _ _
      · have h10 := h i
        have h11 := h' i
        rw [Function.update_of_ne hi] at h10 h11 ⊢
        exact le_antisymm h10 h11
    · simpa using h
    · obtain ⟨s, hs⟩ := h6 (h8 p) (h8 q) (hx (Fin.lt_def.2 (by omega)))
        (.inr ⟨by simpa using h, fun i hi => by simp [hi]⟩)
      have h10 := (hD k _ (h8 p) _ (h8 q) (by simpa using h) fun i hi => by simp [hi]).sign_smul
        ((-1) ^ ∑ i, (Function.update (embed v) k p i : ℕ))
        ((-1) ^ ∑ i, (Function.update (embed v) k q i : ℕ)) s
      rw [hs, h1, h1]
      simpa [h] using h10

end FurtherProofs.SingularCube
