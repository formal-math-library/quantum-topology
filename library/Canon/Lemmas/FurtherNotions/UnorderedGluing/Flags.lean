/-
Values of subdivided decorated tetrahedra.
-/
import Canon.Lemmas.FurtherNotions.UnorderedGluing.FlagTuples
import Canon.Lemmas.FurtherNotions.UnorderedGluing.Permutation
import Canon.Lemmas.ThreeDIndex.Gluing

/-!
# Subdivision of glued decorated tetrahedra

An alternating function of flattened shapes that satisfies the five-term relation, such as the
Rogers dilogarithm modulo `π² / 6` or the Bloch–Wigner dilogarithm, is an alternating cocycle on the
tuples of any family of vectors with logarithms of their areas. So it has the same sum over the
tetrahedra of an oriented gluing and over the flags of a subdivision, whatever vectors are chosen at
the centres of the cells: the terms at the sides cancel, because glued sides have the same vectors
up to a matrix and the gluings are odd.

## Main definitions and results

* `FurtherNotions.UnorderedGluing.Decoration`: vectors up to sign with logarithms of their areas.
* `FurtherNotions.UnorderedGluing.Decoration.sum_value_flag`: subdivision of one tetrahedron.
* `FurtherNotions.UnorderedGluing.sum_flags`: subdivision of a gluing.
-/

noncomputable section

open TuraevViro DecoratedSimplex TupleComplex Finsupp Function Equiv
open scoped MatrixGroups

namespace FurtherNotions.UnorderedGluing

variable {V W X M : Type*} {Φ : ℂ → ℤ → ℤ → M}

/-- The value at a decorated tetrahedron does not change under the action. -/
theorem tetValue_smul (A : SL(2, ℂ)) (σ : Simplex 4) : tetValue Φ (A • σ) = tetValue Φ σ := by
  rw [tetValue, tetValue, Simplex.shape_smul, Simplex.flatP_smul, Simplex.flatQ_smul]

variable [AddCommGroup M]

/-- Vectors up to sign with logarithms of their areas. -/
structure Decoration (V : Type*) where
  /-- The vectors. -/
  vertex : V → SignedVec
  /-- The logarithms. -/
  len : V → V → ℂ
  /-- They are symmetric. -/
  len_comm : ∀ a b, len a b = len b a
  /-- Twice such a number is a logarithm of the squared determinant. -/
  exp_len : ∀ a b, a ≠ b → Complex.exp (2 * len a b) = areaSq (vertex a) (vertex b)

namespace Decoration

variable (d : Decoration V)

/-- The decorated simplex of a tuple of different elements. -/
def simplex {k : ℕ} (w : Fin k → V) (hw : Injective w) : Simplex k where
  vertex i := d.vertex (w i)
  len i j := if i = j then 0 else d.len (w i) (w j)
  len_comm i j := by simp only [eq_comm (a := i), d.len_comm (w i)]
  len_self i := if_pos rfl
  exp_len i j h := by rw [if_neg h, d.exp_len _ _ (hw.ne h)]

/-- Subtuples give the simplices spanned by some of the vertices. -/
theorem comap_simplex {k m : ℕ} (w : Fin k → V) (hw : Injective w) (f : Fin m ↪ Fin k) :
    (d.simplex w hw).comap f = d.simplex (w ∘ f) (hw.comp f.injective) :=
  Simplex.ext rfl fun i j h => by
    simp only [Simplex.comap, simplex, if_neg h, if_neg (f.injective.ne h), comp_apply]

variable (Φ) in
open scoped Classical in
/-- The value at a tuple, zero if an element is repeated. -/
def value (w : Fin 4 → V) : M :=
  if h : Injective w then tetValue Φ (d.simplex w h) else 0

variable (Φ) in
/-- The value at a tuple as a function of chains. -/
def valueHom : Chain V 4 →ₗ[ℤ] M :=
  Finsupp.linearCombination ℤ (d.value Φ)

/-- The value at a tuple as a chain. -/
theorem valueHom_single (w : Fin 4 → V) : d.valueHom Φ (single w 1) = d.value Φ w := by
  simp [valueHom]

/-- The value is alternating. -/
theorem isAlternating_valueHom (hΦ : IsAlternatingCocycle Φ) :
    IsAlternating (d.valueHom Φ) := fun w σ => by
  rw [valueHom_single, valueHom_single]
  by_cases h : Injective w
  · have h' : Injective (w ∘ σ) := h.comp σ.injective
    rw [value, value, dif_pos h, dif_pos h', ← hΦ.permute, permute, comap_simplex]
    rfl
  · have h' : ¬Injective (w ∘ σ) := fun h' => h (by simpa using h'.comp σ.symm.injective)
    rw [value, value, dif_neg h, dif_neg h', smul_zero]

/-- The value vanishes on boundaries. -/
theorem valueHom_bdry (hΦ : IsAlternatingCocycle Φ) (c : Chain V 5) :
    d.valueHom Φ (bdry V 4 c) = 0 := by
  suffices h : d.valueHom Φ ∘ₗ bdry V 4 = 0 from LinearMap.congr_fun h c
  refine hom_ext fun w => ?_
  simp only [LinearMap.comp_apply, bdry_single, map_sum, map_smul, valueHom_single,
    LinearMap.zero_apply]
  by_cases hw : Injective w
  · rw [← hΦ.fiveTerm _ _ _ (isFiveTerm_face (d.simplex w hw))]
    refine Finset.sum_congr rfl fun i _ => ?_
    have h : Injective (w ∘ i.succAbove) := hw.comp i.succAboveEmb.injective
    rw [value, dif_pos h]
    exact congrArg (fun σ => _ • tetValue Φ σ) (d.comap_simplex w hw i.succAboveEmb).symm
  · obtain ⟨a, b, hab, hne⟩ : ∃ a b, w a = w b ∧ a ≠ b := by
      simpa [Injective] using hw
    have hzero : ∀ i, i ≠ a → i ≠ b → d.value Φ (w ∘ i.succAbove) = 0 := fun i hia hib => by
      obtain ⟨a, rfl⟩ := Fin.exists_succAbove_eq hia.symm
      obtain ⟨b, rfl⟩ := Fin.exists_succAbove_eq hib.symm
      exact dif_neg fun h => hne (congrArg _ (h hab))
    rw [Fintype.sum_eq_add a b hne fun i hi => by rw [hzero i hi.1 hi.2, smul_zero]]
    obtain ⟨τ, hτ, hsign⟩ := exists_perm_succAbove (swap a b) a
    have h : w ∘ a.succAbove = (w ∘ b.succAbove) ∘ τ := funext fun j => by
      have := hτ j
      rw [swap_apply_left] at this
      rw [comp_apply, comp_apply, comp_apply, ← this]
      rcases eq_or_ne (a.succAbove j) b with e | e
      · rw [e, swap_apply_right, hab]
      · rw [swap_apply_of_ne_of_ne (Fin.succAbove_ne a j) e]
    have h' := d.isAlternating_valueHom hΦ (w ∘ b.succAbove) τ
    rw [valueHom_single, valueHom_single, ← h] at h'
    rw [swap_apply_left, Perm.sign_swap hne] at hsign
    rw [h', smul_smul, hsign]
    simp

variable (Φ) in
/-- The value of the tetrahedra between a triangle and its subdivision. -/
def sideValue [SemilatticeSup V] (w : Fin 3 → V) : M :=
  d.valueHom Φ (hty supCentre 3 (single w 1))

/-- It is alternating. -/
theorem sideValue_comp_perm [SemilatticeSup V] (hΦ : IsAlternatingCocycle Φ) (w : Fin 3 → V)
    (σ : Perm (Fin 3)) : d.sideValue Φ (w ∘ σ) = (Perm.sign σ : ℤ) • d.sideValue Φ w :=
  isAlternating_comp_hty supCentre_comp_perm (d.isAlternating_valueHom hΦ) w σ

/-- **Subdivision.** The values of the flags of a tuple add up to the one of the tuple and terms
that depend on its sides. -/
theorem sum_value_flag [SemilatticeSup V] (hΦ : IsAlternatingCocycle Φ) (v : Fin 4 → V) :
    ∑ π : Perm (Fin 4), (Perm.sign π : ℤ) • d.value Φ (flag (v ∘ π)) =
      d.value Φ v - ∑ i : Fin 4, (-1 : ℤ) ^ (i : ℕ) • d.sideValue Φ (v ∘ i.succAbove) := by
  have h := congrArg (d.valueHom Φ) (bdry_hty supCentre 2 (single v 1))
  rw [map_add, valueHom_bdry _ hΦ, zero_add, map_sub, sd_supCentre_single, bdry_single] at h
  simp only [map_sum, map_smul] at h
  simp only [← valueHom_single, sideValue]
  rw [h, sub_sub_cancel]

/-- The value does not change when all vectors of a tuple are moved. -/
theorem value_comp_eq {d : Decoration V} {d' : Decoration W} {φ : X → V} {ψ : X → W}
    (hφ : Injective φ) (hψ : Injective ψ) (A : SL(2, ℂ))
    (hv : ∀ x, A • d.vertex (φ x) = d'.vertex (ψ x))
    (hl : ∀ x y, d.len (φ x) (φ y) = d'.len (ψ x) (ψ y)) (w : Fin 4 → X) :
    d.value Φ (φ ∘ w) = d'.value Φ (ψ ∘ w) := by
  by_cases h : Injective w
  · rw [value, value, dif_pos (hφ.comp h), dif_pos (hψ.comp h),
      ← tetValue_smul A]
    refine congrArg (tetValue Φ) (Simplex.ext (funext fun i => hv (w i)) fun i j hij => ?_)
    simp only [Simplex.smul_len, simplex, if_neg hij, comp_apply, hl]
  · rw [value, value, dif_neg fun h' => h h'.of_comp, dif_neg fun h' => h h'.of_comp]

/-- Nor does the value of the tetrahedra between a triangle and its subdivision. -/
theorem sideValue_comp_eq [SemilatticeSup V] [SemilatticeSup W] [SemilatticeSup X]
    {d : Decoration V} {d' : Decoration W} {φ : X → V} {ψ : X → W}
    (hφ : ∀ a b, φ (a ⊔ b) = φ a ⊔ φ b) (hψ : ∀ a b, ψ (a ⊔ b) = ψ a ⊔ ψ b)
    (h : ∀ w : Fin 4 → X, d.value Φ (φ ∘ w) = d'.value Φ (ψ ∘ w)) (w : Fin 3 → X) :
    d.sideValue Φ (φ ∘ w) = d'.sideValue Φ (ψ ∘ w) := by
  have h' : d.valueHom Φ ∘ₗ TupleComplex.map φ 4 = d'.valueHom Φ ∘ₗ TupleComplex.map ψ 4 :=
    hom_ext fun w => by
      simpa only [LinearMap.comp_apply, map_single, valueHom_single] using h w
  rw [sideValue, sideValue, ← map_single, ← map_single, ← map_hty _ _ φ (apply_supCentre φ hφ),
    ← map_hty _ _ ψ (apply_supCentre ψ hψ)]
  exact LinearMap.congr_fun h' _

end Decoration

/-- The nonempty sets of vertices of a simplex. -/
abbrev Cell (k : ℕ) : Type :=
  {s : Finset (Fin k) // s.Nonempty}

/-- Unions of nonempty sets of vertices. -/
abbrev Cell.semilatticeSup (k : ℕ) : SemilatticeSup (Cell k) :=
  Subtype.semilatticeSup fun _ _ h _ => h.mono Finset.subset_union_left

attribute [local instance] Cell.semilatticeSup

namespace Cell

variable {k m : ℕ}

/-- The set of one vertex. -/
def vertex (a : Fin k) : Cell k :=
  ⟨{a}, Finset.singleton_nonempty a⟩

/-- The image of a set of vertices. -/
def map (f : Fin k ↪ Fin m) (s : Cell k) : Cell m :=
  ⟨s.1.map f, s.2.map⟩

/-- Images preserve unions. -/
theorem map_sup (f : Fin k ↪ Fin m) (s s' : Cell k) : map f (s ⊔ s') = map f s ⊔ map f s' :=
  Subtype.ext (Finset.map_union _ _)

/-- Taking images is injective. -/
theorem map_injective (f : Fin k ↪ Fin m) : Injective (map f) := fun _ _ h =>
  Subtype.ext (Finset.map_injective f (Subtype.ext_iff.1 h))

/-- The flag of an ordering of the vertices. -/
theorem flag_vertex (π : Perm (Fin k)) (j : Fin k) :
    (flag (vertex ∘ π) j).1 = (Finset.Ici j).map π.toEmbedding := by
  rw [flag, Finset.apply_sup'_eq_sup'_comp _ Subtype.val fun _ _ => rfl]
  ext a
  rw [Finset.mem_sup']
  simp only [Finset.mem_Ici, vertex, comp_apply, Finset.mem_singleton, Finset.mem_map_equiv]
  exact ⟨fun ⟨i, hi, e⟩ => by rwa [e, π.symm_apply_apply], fun h =>
    ⟨_, h, (π.apply_symm_apply a).symm⟩⟩

end Cell

/-- The vectors of the sets of vertices of a decorated tetrahedron with the numbers of the
tetrahedron between vertices and principal logarithms otherwise. -/
def cellDecoration (D : Simplex 4) (U : Finset (Fin 4) → SignedVec)
    (hU : ∀ s s' : Finset (Fin 4), s.Nonempty → s'.Nonempty → s ≠ s' → areaSq (U s) (U s') ≠ 0)
    (hD : ∀ b, D.vertex b = U {b}) : Decoration (Cell 4) where
  vertex s := U s.1
  len s s' := if s.1.card = 1 ∧ s'.1.card = 1 then ∑ a ∈ s.1, ∑ b ∈ s'.1, D.len a b
    else Complex.log (areaSq (U s.1) (U s'.1)) / 2
  len_comm s s' := by
    refine if_congr and_comm ?_ (by rw [areaSq_comm])
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => D.len_comm _ _
  exp_len s s' h := by
    have h' : s.1 ≠ s'.1 := Subtype.coe_ne_coe.2 h
    split_ifs with hs
    · obtain ⟨⟨a, ha⟩, b, hb⟩ := hs.imp Finset.card_eq_one.1 Finset.card_eq_one.1
      rw [ha, hb, Finset.sum_singleton, Finset.sum_singleton, ← hD, ← hD]
      exact D.exp_len a b fun e => h' (by rw [ha, hb, e])
    · rw [mul_div_cancel₀ _ two_ne_zero, Complex.exp_log (hU _ _ s.2 s'.2 h')]

variable {D : Simplex 4} {U : Finset (Fin 4) → SignedVec}
  {hU : ∀ s s' : Finset (Fin 4), s.Nonempty → s'.Nonempty → s ≠ s' → areaSq (U s) (U s') ≠ 0}
  {hD : ∀ b, D.vertex b = U {b}}

/-- The value at the vertices is that of the tetrahedron. -/
theorem value_vertex : (cellDecoration D U hU hD).value Φ Cell.vertex = tetValue Φ D := by
  have h : Injective (Cell.vertex : Fin 4 → Cell 4) := fun a b h =>
    Finset.singleton_injective (Subtype.ext_iff.1 h)
  rw [Decoration.value, dif_pos h]
  refine congrArg (tetValue Φ) (Simplex.ext (funext fun b => (hD b).symm) fun i j hij => ?_)
  simp [Decoration.simplex, cellDecoration, Cell.vertex, hij]

/-- The value at a flag is that of the principal decoration. -/
theorem value_flag (π : Perm (Fin 4))
    (h : ∀ i j : Fin 4, i ≠ j → areaSq (U ((Finset.Ici i).map π.toEmbedding))
      (U ((Finset.Ici j).map π.toEmbedding)) ≠ 0) :
    (cellDecoration D U hU hD).value Φ (flag (Cell.vertex ∘ π)) =
      tetValue Φ (Simplex.ofVertices (fun k => U ((Finset.Ici k).map π.toEmbedding)) h) := by
  have hinj : Injective (flag (Cell.vertex ∘ π)) := fun i j hij => by
    have h1 := congrArg (fun s : Cell 4 => s.1.card) hij
    simp only [Cell.flag_vertex, Finset.card_map, Fin.card_Ici] at h1
    omega
  rw [Decoration.value, dif_pos hinj]
  refine congrArg (tetValue Φ) (Simplex.ext (funext fun b => ?_) fun i j hij => ?_)
  · exact congrArg U (Cell.flag_vertex π b)
  · simp only [Decoration.simplex, cellDecoration, Cell.flag_vertex, Simplex.ofVertices, if_neg hij,
      Finset.card_map, Fin.card_Ici]
    exact if_neg fun h => hij (by omega)

variable {N : Type*} [TopologicalSpace N] {T : GluedTetrahedra N}

/-- **Subdivision of a gluing.** The values of glued decorated tetrahedra add up to those of the
flags of a subdivision with principal decorations. -/
theorem sum_flags (hΦ : IsAlternatingCocycle Φ) (hT : T.IsOrientedIdeal)
    (U : T.Tet → Finset (Fin 4) → SignedVec)
    (hU : ∀ t (s s' : Finset (Fin 4)), s.Nonempty → s'.Nonempty → s ≠ s' →
      areaSq (U t s) (U t s') ≠ 0)
    (hside : ∀ t i, ∃ A : SL(2, ℂ), ∀ s : Finset (Fin 4), s.Nonempty → i ∉ s →
      A • U t s = U (T.neighbourSide t i).1 (s.map (T.gluingPerm t i).toEmbedding))
    (D : T.Tet → Simplex 4) (hD : ∀ t b, (D t).vertex b = U t {b})
    (hlen : ∀ t i b c, b ≠ i → c ≠ i → (D (T.neighbourSide t i).1).len (T.gluingPerm t i b)
      (T.gluingPerm t i c) = (D t).len b c)
    (G : T.Tet → Perm (Fin 4) → Simplex 4)
    (hG : ∀ t (π : Perm (Fin 4)), ∃ h, G t π =
      Simplex.ofVertices (fun k => U t ((Finset.Ici k).map π.toEmbedding)) h) :
    ∑ t, ∑ π : Perm (Fin 4), (Perm.sign π : ℤ) • tetValue Φ (G t π) = ∑ t, tetValue Φ (D t) := by
  let d : T.Tet → Decoration (Cell 4) := fun t => cellDecoration (D t) (U t) (hU t) (hD t)
  let f : T.Tet × Fin 4 → M := fun x =>
    (-1 : ℤ) ^ (x.2 : ℕ) • (d x.1).sideValue Φ (Cell.vertex ∘ x.2.succAbove)
  have hf : ∀ x, f x + f (T.neighbourSide x.1 x.2) = 0 := fun ⟨t, i⟩ => by
    obtain ⟨A, hA⟩ := hside t i
    set g := T.gluingPerm t i with hg
    set t' := (T.neighbourSide t i).1
    have hi : g i = (T.neighbourSide t i).2 := T.gluingPerm_apply_self t i
    have hA' : ∀ s : Cell 3, A • U t (s.1.map i.succAboveEmb) =
        U t' (s.1.map (i.succAboveEmb.trans g.toEmbedding)) := fun s => by
      rw [hA _ (s.2.map) (by simp [Fin.succAbove_ne]), Finset.map_map]
    have h : (d t).sideValue Φ (Cell.map i.succAboveEmb ∘ Cell.vertex) =
        (d t').sideValue Φ (Cell.map (i.succAboveEmb.trans g.toEmbedding) ∘ Cell.vertex) :=
      Decoration.sideValue_comp_eq (Cell.map_sup _) (Cell.map_sup _)
        (Decoration.value_comp_eq (Cell.map_injective _) (Cell.map_injective _) A hA' fun s s' => by
          simp only [d, cellDecoration, Cell.map, Finset.card_map, Finset.sum_map]
          refine if_congr Iff.rfl ?_ ?_
          · exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
              (hlen t i _ _ (Fin.succAbove_ne i a) (Fin.succAbove_ne i b)).symm
          · rw [← hA', ← hA', areaSq_smul]) _
    obtain ⟨τ, hτ, hsign⟩ := exists_perm_succAbove g i
    have e : Cell.map i.succAboveEmb ∘ Cell.vertex = Cell.vertex ∘ i.succAbove :=
      funext fun j => Subtype.ext (Finset.map_singleton _ _)
    have e' : Cell.map (i.succAboveEmb.trans g.toEmbedding) ∘ Cell.vertex =
        (Cell.vertex ∘ (g i).succAbove) ∘ τ :=
      funext fun j => Subtype.ext <| (Finset.map_singleton _ _).trans (congrArg _ (hτ j))
    rw [hT.sign_gluingPerm] at hsign
    show (-1 : ℤ) ^ (i : ℕ) • (d t).sideValue Φ (Cell.vertex ∘ i.succAbove) +
      (-1 : ℤ) ^ ((T.neighbourSide t i).2 : ℕ) •
        (d t').sideValue Φ (Cell.vertex ∘ (T.neighbourSide t i).2.succAbove) = 0
    rw [← hi, ← e, h, e', Decoration.sideValue_comp_perm _ hΦ, smul_smul, hsign, Units.val_neg,
      Units.val_one, mul_neg_one, neg_smul, neg_add_cancel]
  have hsum : ∑ x, f x = 0 := Finset.sum_involution (fun x _ => T.neighbourSide x.1 x.2)
    (fun x _ => hf x) (fun x _ _ => T.neighbourSide_ne x.1 x.2) (fun _ _ => Finset.mem_univ _)
    fun x _ => T.neighbourSide_neighbourSide x.1 x.2
  have ht : ∀ t, ∑ π : Perm (Fin 4), (Perm.sign π : ℤ) • tetValue Φ (G t π) =
      tetValue Φ (D t) - ∑ i, f (t, i) := fun t => by
    rw [← value_vertex (U := U t) (hU := hU t) (hD := hD t), ← Decoration.sum_value_flag _ hΦ]
    refine Finset.sum_congr rfl fun π _ => ?_
    obtain ⟨h, e⟩ := hG t π
    rw [e, value_flag]
  rw [Finset.sum_congr rfl fun t _ => ht t, Finset.sum_sub_distrib, ← Fintype.sum_prod_type',
    hsum, sub_zero]

end FurtherNotions.UnorderedGluing

end
