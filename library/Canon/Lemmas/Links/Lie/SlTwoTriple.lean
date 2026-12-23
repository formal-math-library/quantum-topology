import Canon.Algebra.Lie.BelavinDrinfeld.Trigonometric
import Canon.Lemmas.Lie.Sl2Roots
import Canon.Lemmas.Lie.Sl2TraceForm
import Canon.Lemmas.Lie.TrigonometricRMatrix.TripleIsomorphism

/-!
# A triple on the extended diagram of `sl₂`

The extended simple roots of `sl₂` over the complex numbers are the positive root `α` and `-α`. This
file describes the Belavin–Drinfeld triple `α ↦ -α`, its isomorphism, which sends `e` to `f`, and
the Cartan part `h ⊗ h / 4`.
-/

noncomputable section

open LieModule hiding traceForm
open Module TensorProduct LieAlgebra LieAlgebra.BelavinDrinfeld LieAlgebra.IsKilling
open LieAlgebra.SpecialLinear Sl2Chevalley

attribute [local instance 100] LieRing.ofAssociativeRing

namespace Published.Lie.SlTwo

/-- The base of the positive root. -/
abbrev base : (rootSystem (cartan ℂ)).Base := (basis ℂ).base

/-- The label of the positive root. -/
def label : base.support := (basis ℂ).baseSupportEquiv ()

/-- The positive root. -/
abbrev root : Dual ℂ (cartan ℂ) := (rootSystem (cartan ℂ)).root label.1

theorem root_hCartan : root (hCartan ℂ) = 2 := by
  rw [show root = (basis ℂ).baseSupp () from (basis ℂ).coe_baseSupportEquiv_apply (),
    show hCartan ℂ = (basis ℂ).h' () from rfl, Basis.baseSupp_apply_h']
  norm_num [basis]

/-- A linear form on the Cartan subalgebra is fixed by its value at `h`. -/
theorem form_ext {φ ψ : Dual ℂ (cartan ℂ)} (h : φ (hCartan ℂ) = ψ (hCartan ℂ)) : φ = ψ := by
  refine LinearMap.ext fun x ↦ ?_
  rw [eq_smul_hCartan ℂ x, map_smul, map_smul, h]

/-- There are two roots. -/
theorem root_eq_or (β : (cartan ℂ).root) :
    β = label.1 ∨ β = (rootSystem (cartan ℂ)).reflectionPerm label.1 label.1 := by
  refine (root_apply_hCartan ℂ β).imp (fun h ↦ ?_) fun h ↦ ?_ <;>
    refine (rootSystem (cartan ℂ)).root.injective (form_ext (h.trans ?_))
  · exact root_hCartan.symm
  · rw [RootPairing.root_reflectionPerm, RootPairing.reflection_apply_self, LinearMap.neg_apply,
      root_hCartan]

theorem root_reflectionPerm_label : (rootSystem (cartan ℂ)).root
    ((rootSystem (cartan ℂ)).reflectionPerm label.1 label.1) = -root := by
  rw [RootPairing.root_reflectionPerm, RootPairing.reflection_apply_self]

theorem root_ne_neg : root ≠ -root := fun h ↦ by
  have := LinearMap.congr_fun h (hCartan ℂ)
  rw [LinearMap.neg_apply, root_hCartan] at this
  norm_num at this

/-- The positive root is the highest root. -/
theorem height_le (β : (cartan ℂ).root) : base.height β ≤ base.height label.1 := by
  have h : base.height label.1 = 1 := RootPairing.Base.height_one_of_mem_support label.2
  let := (rootSystem (cartan ℂ)).indexNeg
  rcases root_eq_or β with rfl | rfl
  · exact le_rfl
  · change base.height (-label.1) ≤ _
    rw [RootPairing.Base.height_reflectionPerm_self, h]
    norm_num

/-- The extended simple roots. -/
abbrev labels : Option base.support → Dual ℂ (cartan ℂ) := extendedSimpleRoot base label.1 height_le

/-- The triple sending one label to another one of the same length. -/
def singleTriple {V ι : Type*} [AddCommGroup V] [Module ℂ V] {B : LinearMap.BilinForm ℂ V}
    {φ : ι → V} (i j : ι) (hne : j ≠ i) (h : B (φ j) (φ j) = B (φ i) (φ i)) :
    BelavinDrinfeldTriple B φ where
  source := {i}
  target := {j}
  map :=
    { toFun := fun _ ↦ ⟨j, Finset.mem_singleton_self _⟩
      invFun := fun _ ↦ ⟨i, Finset.mem_singleton_self _⟩
      left_inv := fun x ↦ Subtype.ext (Finset.mem_singleton.1 x.2).symm
      right_inv := fun x ↦ Subtype.ext (Finset.mem_singleton.1 x.2).symm }
  form_map := by
    rintro ⟨x, hx⟩ ⟨y, hy⟩
    obtain rfl := Finset.mem_singleton.1 hx
    obtain rfl := Finset.mem_singleton.1 hy
    exact h
  nilpotent γ := ⟨0, fun _ ↦ γ, rfl, fun j ↦ j.elim0, by simpa using hne⟩

theorem labels_none : labels none = -root := rfl

theorem labels_some : labels (some label) = root := rfl

theorem dualForm_labels :
    (cartan ℂ).dualForm (traceForm ℂ) (labels none) (labels none) =
      (cartan ℂ).dualForm (traceForm ℂ) (labels (some label)) (labels (some label)) := by
  rw [labels_none, labels_some, map_neg, map_neg, LinearMap.neg_apply, neg_neg]

/-- The triple `α ↦ -α`. -/
def triple : BelavinDrinfeldTriple ((cartan ℂ).dualForm (traceForm ℂ)) labels :=
  singleTriple (some label) none (Option.some_ne_none label).symm dualForm_labels

theorem source_eq (γ : triple.source) : γ = ⟨some label, Finset.mem_singleton_self _⟩ :=
  Subtype.ext (Finset.mem_singleton.1 γ.2)

theorem sum_source {M : Type*} [AddCommMonoid M] (F : triple.source → M) :
    ∑ γ, F γ = F ⟨some label, Finset.mem_singleton_self _⟩ :=
  Finset.sum_eq_single _ (fun γ _ h ↦ absurd (source_eq γ) h) fun h ↦ absurd (Finset.mem_univ _) h

theorem labels_source (γ : triple.source) : labels γ = root :=
  congrArg labels (Finset.mem_singleton.1 γ.2)

theorem sum_nsmul_apply {V ι : Type*} [AddCommGroup V] [Module ℂ V] [Fintype ι] (c : ι → ℕ)
    (φ : ι → Dual ℂ V) (x : V) (a : ℂ) (h : ∀ i, φ i x = a) :
    (∑ i, c i • φ i) x = a * (∑ i, c i : ℕ) := by
  simp [h, Finset.mul_sum, mul_comm]

/-- A combination of the labels of the first set. -/
def labelSum (c : triple.source → ℕ) : Dual ℂ (cartan ℂ) := ∑ γ, c γ • labels γ

theorem labelSum_hCartan (c : triple.source → ℕ) :
    labelSum c (hCartan ℂ) = 2 * (∑ γ, c γ : ℕ) :=
  sum_nsmul_apply c (fun γ ↦ labels γ) (hCartan ℂ) 2 fun γ ↦ by rw [labels_source, root_hCartan]

theorem labelSum_eq_root_iff (c : triple.source → ℕ) : labelSum c = root ↔ c = fun _ ↦ 1 := by
  constructor
  · intro h
    have h1 : (2 : ℂ) = 2 * (∑ γ, c γ : ℕ) := root_hCartan.symm.trans
      ((LinearMap.congr_fun h (hCartan ℂ)).symm.trans (labelSum_hCartan c))
    rw [sum_source] at h1
    have h2 : c ⟨some label, Finset.mem_singleton_self _⟩ = 1 :=
      Nat.cast_injective (R := ℂ) (by push_cast; linear_combination -h1 / 2)
    exact funext fun γ ↦ source_eq γ ▸ h2
  · rintro rfl
    refine form_ext ?_
    rw [labelSum_hCartan, sum_source, root_hCartan]
    norm_num

/-- The positive root is the only root of the first set. -/
theorem isSourceRoot_iff (x : Dual ℂ (cartan ℂ)) :
    IsSourceRoot height_le triple.source x ↔ x = root := by
  constructor
  · rintro ⟨⟨β, rfl⟩, c, hc⟩
    replace hc : _ = labelSum c := hc
    rcases root_eq_or β with rfl | rfl
    · rfl
    obtain ⟨n, h⟩ : ∃ n : ℕ, (-root) (hCartan ℂ) = 2 * n :=
      ⟨_, (LinearMap.congr_fun (root_reflectionPerm_label.symm.trans hc) (hCartan ℂ)).trans
        (labelSum_hCartan c)⟩
    rw [LinearMap.neg_apply, root_hCartan] at h
    have : ((n + 1 : ℕ) : ℂ) = 0 := by push_cast; linear_combination -h / 2
    exact absurd this (Nat.cast_ne_zero.2 n.succ_ne_zero)
  · rintro rfl
    exact ⟨⟨label.1, rfl⟩, fun _ ↦ 1, ((labelSum_eq_root_iff _).2 rfl).symm⟩

/-- The triple changes signs. -/
theorem eq_neg_of_maps {x y : Dual ℂ (cartan ℂ)} (h : triple.Maps x y) : y = -x := by
  obtain ⟨c, hx, hy⟩ := h
  have h1 := hx.trans ((sum_source _).trans (congrArg (c _ • ·) (labels_source _)))
  have h2 : y = c _ • -root := hy.trans (sum_source _)
  exact h2.trans ((smul_neg _ _).trans (congrArg Neg.neg h1.symm))

/-- There is one iterate of the triple on the roots of the first set: the first one on the positive
root. -/
theorem iterate_iff (k n : ℕ) (c : triple.source → ℕ) :
    (1 ≤ k ∧ ∑ γ, c γ = n ∧ (∃ β : (cartan ℂ).root, labelSum c = (rootSystem (cartan ℂ)).root β) ∧
      ∀ i < k, ∃ x, triple.MapsPow i (labelSum c) x ∧ IsSourceRoot height_le triple.source x) ↔
    n = 1 ∧ k = 1 ∧ c = fun _ ↦ 1 := by
  simp only [isSourceRoot_iff, exists_eq_right]
  constructor
  · rintro ⟨hk, hn, -, hch⟩
    have hc : labelSum c = root := hch 0 hk
    obtain rfl := (labelSum_eq_root_iff c).1 hc
    refine ⟨hn.symm.trans (sum_source _), ?_, rfl⟩
    by_contra hk1
    obtain ⟨z, hz, hz'⟩ := hch 1 (by omega)
    obtain rfl : root = z := hc.symm.trans hz
    exact root_ne_neg (eq_neg_of_maps hz')
  · rintro ⟨hn, rfl, rfl⟩
    have hc := (labelSum_eq_root_iff _).2 rfl
    refine ⟨le_rfl, (sum_source _).trans hn.symm, ⟨label.1, hc⟩, fun i hi ↦ ?_⟩
    obtain rfl := Nat.lt_one_iff.1 hi
    exact hc

/-- A sum over the iterates of the triple on the roots of degree `n`. -/
theorem finsum_iterates {M : Type*} [AddCommMonoid M] (F : ℕ → Dual ℂ (cartan ℂ) → M) (n : ℕ) :
    (∑ᶠ p ∈ {p : ℕ × (triple.source → ℕ) | 1 ≤ p.1 ∧ ∑ γ, p.2 γ = n ∧
        (∃ β : (cartan ℂ).root, labelSum p.2 = (rootSystem (cartan ℂ)).root β) ∧
        ∀ i < p.1, ∃ x, triple.MapsPow i (labelSum p.2) x ∧ IsSourceRoot height_le triple.source x},
      F p.1 (labelSum p.2)) = if n = 1 then F 1 root else 0 := by
  refine (finsum_mem_congr (t := {p | n = 1 ∧ p.1 = 1 ∧ p.2 = fun _ ↦ 1})
    (Set.ext fun p ↦ iterate_iff p.1 n p.2) fun _ _ ↦ rfl).trans ?_
  split_ifs with hn
  · refine (finsum_mem_congr (t := {(1, fun _ ↦ 1)}) (Set.ext fun p ↦ ?_) fun _ _ ↦ rfl).trans ?_
    · exact (and_iff_right hn).trans (Prod.ext_iff (y := (1, fun _ ↦ 1))).symm
    · exact (finsum_mem_singleton ..).trans (congrArg (F 1) ((labelSum_eq_root_iff _).2 rfl))
  · exact (finsum_mem_congr (t := ∅) (Set.ext fun p ↦ iff_of_false (fun h ↦ hn h.1) id)
      fun _ _ ↦ rfl).trans finsum_mem_empty

/-- The vectors `e` and `f` of the two roots. -/
def rootVector (φ : Dual ℂ (cartan ℂ)) : sl (Fin 2) ℂ :=
  if φ (hCartan ℂ) = 2 then e ℂ else if φ (hCartan ℂ) = -2 then f ℂ else 0

theorem rootVector_root : rootVector root = e ℂ := if_pos root_hCartan

theorem rootVector_neg_root : rootVector (-root) = f ℂ := by
  rw [rootVector, LinearMap.neg_apply, root_hCartan, if_neg (by norm_num), if_pos rfl]

theorem traceForm_values : traceForm ℂ (e ℂ) (f ℂ) = 1 ∧ traceForm ℂ (f ℂ) (e ℂ) = 1 ∧
    traceForm ℂ (f ℂ) (f ℂ) = 0 ∧ traceForm ℂ (f ℂ) (h ℂ) = 0 ∧ traceForm ℂ (h ℂ) (e ℂ) = 0 := by
  simp [traceForm_apply, e, f, h, val_single, val_singleSubSingle]

theorem mem_rootSpace :
    e ℂ ∈ rootSpace (cartan ℂ) root ∧ f ℂ ∈ rootSpace (cartan ℂ) ⇑(-root) := by
  have h (x) : root x = 2 * x.1.val 0 0 := by
    conv_lhs => rw [eq_smul_hCartan ℂ x]
    rw [map_smul, root_hCartan, smul_eq_mul, mul_comm]
  exact ⟨e_mem_rootSpace ℂ h, f_mem_rootSpace ℂ fun x ↦ by rw [LinearMap.neg_apply, h]⟩

/-- The vectors of the two roots are normalised. -/
theorem isNormalisedRootVectors :
    IsNormalisedRootVectors (traceForm ℂ) (cartan ℂ) rootVector := by
  intro β
  rcases root_eq_or β with rfl | rfl
  · rw [rootVector_root, rootVector_neg_root]
    exact ⟨mem_rootSpace.1, traceForm_values.1⟩
  · rw [root_reflectionPerm_label, neg_neg, rootVector_root, rootVector_neg_root]
    exact ⟨mem_rootSpace.2, traceForm_values.2.1⟩

/-- The vectors `f` and `e` of the labels `-α` and `α`. -/
def labelE (o : Option base.support) : sl (Fin 2) ℂ := o.elim (f ℂ) fun _ ↦ e ℂ

/-- The vectors `e` and `f` of the opposites of the labels `-α` and `α`. -/
def labelF (o : Option base.support) : sl (Fin 2) ℂ := o.elim (e ℂ) fun _ ↦ f ℂ

theorem label_mem_rootSpace (o : Option base.support) :
    labelE o ∈ rootSpace (cartan ℂ) (labels o) ∧
      labelF o ∈ rootSpace (cartan ℂ) ⇑(-labels o) ∧ traceForm ℂ (labelE o) (labelF o) = 1 := by
  cases o with
  | none =>
    rw [labels_none, neg_neg]
    exact ⟨mem_rootSpace.2, mem_rootSpace.1, traceForm_values.2.1⟩
  | some s =>
    obtain ⟨i, rfl⟩ := (basis ℂ).baseSupportEquiv.surjective s
    exact ⟨mem_rootSpace.1, mem_rootSpace.2, traceForm_values.1⟩

theorem existsUnique_isom : ∃! ϑ, IsTripleIsomorphism triple labelE labelF ϑ :=
  existsUnique_isTripleIsomorphism height_le label_mem_rootSpace (nondegenerate_traceForm ℂ)
    (isSymm_traceForm ℂ) (lieInvariant_traceForm ℂ) triple

/-- The isomorphism of the triple. -/
def isom : rootSubalgebra labels triple.source ≃ₗ⁅ℂ⁆ rootSubalgebra labels triple.target :=
  existsUnique_isom.choose

theorem isTripleIsomorphism_isom : IsTripleIsomorphism triple labelE labelF isom :=
  existsUnique_isom.choose_spec.1

/-- It sends `e` to `f`. -/
theorem iterateOn_isom : iterateOn isom 1 (e ℂ) = f ℂ := by
  obtain ⟨⟨he, h⟩, -⟩ :=
    isTripleIsomorphism_isom.2.2.2 ⟨some label, Finset.mem_singleton_self _⟩
  exact (dif_pos he).trans h

/-- The Cartan part `h ⊗ h / 4`. -/
def cartanPart : cartan ℂ ⊗[ℂ] cartan ℂ := (4⁻¹ : ℂ) • (hCartan ℂ ⊗ₜ[ℂ] hCartan ℂ)

end Published.Lie.SlTwo

end
