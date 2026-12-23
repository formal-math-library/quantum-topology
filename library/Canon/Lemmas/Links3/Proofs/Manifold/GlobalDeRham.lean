/-
The de Rham complex of the manifold glued from a chart atlas.
-/
import Canon.Lemmas.Links3.Proofs.Complex.GluedKahler
import Canon.Lemmas.Links3.Proofs.Manifold.WedgeOfForms
import Canon.Lemmas.QuantumGroup.Positivity.Hodge.ChernWeil.Fields
import Canon.Published3.Manifold.DeRhamAlgebra

/-!
# Global families of forms as a de Rham complex

In the proof of the Hodge–Riemann relations the forms on a compact complex manifold are the families
of fields of forms in its charts that the transition maps respect.  They form an algebra with a
grading and a differential, which is the de Rham complex of the manifold glued from the charts.

## Main results

* `Published3.Links.GluedAtlas.exists_algEquiv_deRhamAlgebra`: the isomorphism with the official de
  Rham complex.
-/

open HodgeRiemann
open scoped Manifold ContDiff

set_option maxSynthPendingDepth 3

noncomputable section

namespace Published3.Links.GluedAtlas

open CoordinateForms

variable {ι : Type} [Fintype ι] {d : ℕ} (X : ChartAtlas ι d)

/-- The smooth form of degree `q` on the glued manifold that a global family gives. -/
def gradedForm (q : ℕ) :
    X.globalForms →ₗ[ℝ] Manifold.smoothForms 𝓘(ℝ, Fin d → ℂ) (Space X) q where
  toFun f := ⟨form f.1 q, isSmoothForm_form f.2 q⟩
  map_add' _ _ := Subtype.ext (funext fun _ => map_add (alternating q) _ _)
  map_smul' _ _ := Subtype.ext (funext fun _ => map_smul (alternating q) _ _)

/-- The smooth forms of all degrees on the glued manifold that a global family gives. -/
def deRhamMap : X.globalForms →ₗ[ℝ] DeRhamForms 𝓘(ℝ, Fin d → ℂ) (Space X) :=
  ∑ q ∈ Finset.range (Module.finrank ℝ (Fin d → ℂ) + 1),
    DeRhamForms.of 𝓘(ℝ, Fin d → ℂ) (Space X) q ∘ₗ gradedForm X q

variable {X}

/-- The part of degree `p` of a smooth form of another degree. -/
theorem formAlgebra_of_ne {p q : ℕ} (h : p ≠ q)
    (η : Manifold.smoothForms 𝓘(ℝ, Fin d → ℂ) (Space X) q) :
    DeRhamForms.of 𝓘(ℝ, Fin d → ℂ) (Space X) q η p = 0 :=
  DirectSum.of_eq_of_ne (β := fun q => Manifold.smoothForms 𝓘(ℝ, Fin d → ℂ) (Space X) q) _ _ _ h

/-- The parts of the smooth forms that a global family gives. -/
theorem deRhamMap_apply (f : X.globalForms) (q : ℕ) : deRhamMap X f q = gradedForm X q f := by
  have h (p : ℕ) : DeRhamForms.of 𝓘(ℝ, Fin d → ℂ) (Space X) p (gradedForm X p f) q =
      if p = q then gradedForm X q f else 0 := by
    split_ifs with h
    · subst h
      exact DeRhamForms.of_apply _
    · exact formAlgebra_of_ne (Ne.symm h) _
  rw [deRhamMap, LinearMap.sum_apply, DFinsupp.finsetSum_apply]
  refine (Finset.sum_congr rfl fun p _ => h p).trans ?_
  rw [Finset.sum_ite_eq']
  split_ifs with hq
  · rfl
  · exact Subtype.ext (funext fun x => (ContinuousAlternatingMap.eq_zero_of_finrank_lt
      (E := Fin d → ℂ) (by simpa using hq) _).symm)

/-- The alternating forms of a form of degree `q` in the other degrees vanish. -/
theorem alternating_eq_zero {p q : ℕ} {f : Form d} (hf : f ∈ Form.gr d q) (h : p ≠ q) :
    alternating p f = 0 := by
  obtain ⟨e, he⟩ := exists_alternating_equiv d
  let g := e.symm (Pi.single q (alternating q f))
  have hg (p) : alternating p g =
      (Pi.single q (alternating q f) : (q : ℕ) → (Fin d → ℂ) [⋀^Fin q]→L[ℝ] ℝ) p :=
    (he _ _).symm.trans (congrFun (e.apply_symm_apply _) p)
  have hfg : f = g := Form.ext fun s => by
    refine (alternating_apply_card f s).symm.trans (Eq.trans ?_ (alternating_apply_card g s))
    rw [hg]
    by_cases hs : s.card = q
    · subst hs
      rw [Pi.single_eq_same]
    · rw [Pi.single_eq_of_ne hs]
      exact (alternating_apply_card f s).trans (hf s hs)
  rw [hfg, hg, Pi.single_eq_of_ne h]

/-- A global family has degree `q` if and only if its forms of all other degrees vanish. -/
theorem mem_gr_iff {f : X.globalForms} {q : ℕ} :
    f.1 ∈ ChartAtlas.gr q ↔ ∀ p, p ≠ q → gradedForm X p f = 0 := by
  refine ⟨fun h p hp => Subtype.ext (funext fun _ => alternating_eq_zero (h _ _) hp),
    fun h σ z s hs => (alternating_apply_card (f.1 σ z) s).symm.trans ?_⟩
  have h1 : form (X := X) f.1 s.card = 0 := congrArg Subtype.val (h _ hs)
  rw [← pullback_form f.2, h1]
  rfl

variable (X) in
/-- Smooth forms on the glued manifold are the same as global families. -/
theorem bijective_deRhamMap : Function.Bijective (deRhamMap X) := by
  obtain ⟨e, he⟩ := exists_alternating_equiv d
  constructor
  · refine (injective_iff_map_eq_zero _).2 fun f hf => Subtype.ext ?_
    funext σ z
    refine e.injective (funext fun q => ?_)
    have h : form (X := X) f.1 q = 0 := congrArg Subtype.val ((deRhamMap_apply f q).symm.trans
      (congrArg (fun η : DeRhamForms 𝓘(ℝ, Fin d → ℂ) (Space X) => η q) hf))
    refine ((he _ _).trans ((pullback_form f.2).symm.trans ?_)).trans
      (congrFun (map_zero e) q).symm
    rw [h]
    rfl
  · intro η
    let P (σ : ι) (z : Fin d → ℂ) (q : ℕ) : (Fin d → ℂ) [⋀^Fin q]→L[ℝ] ℝ :=
      Manifold.pullback 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) (param X σ) (η q).1 z
    have hf (σ z q) : alternating q (e.symm (P σ z)) = P σ z q :=
      (he _ _).symm.trans (congrFun (e.apply_symm_apply (P σ z)) q)
    refine ⟨⟨fun σ z => e.symm (P σ z),
      (isGlobal_iff _).2 fun q => ⟨(η q).1, (η q).2, fun σ z => (hf σ z q).symm⟩⟩,
      DFinsupp.ext fun q => (deRhamMap_apply _ q).trans (Subtype.ext (funext fun x => ?_))⟩
    exact (hf _ _ _).trans (apply_eq_pullback (η q).1 x).symm

/-- The smooth forms that a global family of degree `q` gives. -/
theorem deRhamMap_of_mem {f : X.globalForms} {q : ℕ} (hf : f.1 ∈ ChartAtlas.gr q) :
    deRhamMap X f = DeRhamForms.of 𝓘(ℝ, Fin d → ℂ) (Space X) q (gradedForm X q f) := by
  refine DFinsupp.ext fun p => (deRhamMap_apply f p).trans ?_
  by_cases hp : p = q
  · subst hp
    exact (DeRhamForms.of_apply _).symm
  · rw [mem_gr_iff.1 hf p hp, formAlgebra_of_ne hp]

/-- Every global family is a sum of families that have a degree. -/
theorem globalForms_induction {P : X.globalForms → Prop} (f : X.globalForms)
    (hgr : ∀ (q : ℕ) (f : X.globalForms), f.1 ∈ ChartAtlas.gr q → P f)
    (hadd : ∀ f g, P f → P g → P (f + g)) : P f := by
  let e := LinearEquiv.ofBijective (deRhamMap X) (bijective_deRhamMap X)
  rw [← e.symm_apply_apply f]
  induction e f using DirectSum.induction_on with
  | zero => rw [map_zero]; exact hgr 0 0 (zero_mem _)
  | add η θ hη hθ => rw [map_add]; exact hadd _ _ hη hθ
  | of q η =>
    refine hgr q _ (mem_gr_iff.2 fun p hp => ?_)
    rw [← deRhamMap_apply]
    exact (congrArg (fun η : DeRhamForms 𝓘(ℝ, Fin d → ℂ) (Space X) => η p)
      (e.apply_symm_apply _)).trans (formAlgebra_of_ne hp η)

/-- The product of global families is the wedge product. -/
theorem deRhamMap_mul (f g : X.globalForms) :
    deRhamMap X (f * g) = deRhamMap X f * deRhamMap X g := by
  induction f using globalForms_induction with
  | hadd f f' hf hf' => rw [add_mul, map_add, map_add, add_mul, hf, hf']
  | hgr p f hf =>
    induction g using globalForms_induction with
    | hadd g g' hg hg' => rw [mul_add, map_add, map_add, mul_add, hg, hg']
    | hgr q g hg =>
      have hfg : (f * g).1 ∈ ChartAtlas.gr (p + q) := fun σ z =>
        Form.mul_mem_gr (hf σ z) (hg σ z)
      rw [deRhamMap_of_mem hfg, deRhamMap_of_mem hf, deRhamMap_of_mem hg, DeRhamForms.of_mul_of]
      exact congrArg _ (Subtype.ext (funext fun x => alternating_mul (hf _ _) (hg _ _)))

variable (X) in
/-- **The de Rham complex.** The global families of forms, with their degrees and the exterior
derivative, are the official de Rham complex of the glued manifold: a family corresponds to its
forms in all degrees, and this is an isomorphism of algebras that respects the differentials and the
degrees. -/
theorem exists_algEquiv_deRhamAlgebra :
    ∃ e : X.globalForms ≃ₐ[ℝ] DeRhamForms 𝓘(ℝ, Fin d → ℂ) (Space X),
      (∀ f q, (e f q).1 = form f.1 q) ∧
      (∀ f, e (X.globalDifferential.d f) =
        (deRhamAlgebra 𝓘(ℝ, Fin d → ℂ) (Space X)).obj.d (e f)) ∧
      ∀ f (q : ℕ), f ∈ X.globalDifferential.gr q ↔
        e f ∈ (deRhamAlgebra 𝓘(ℝ, Fin d → ℂ) (Space X)).obj.deg (-q) := by
  let e := LinearEquiv.ofBijective (deRhamMap X) (bijective_deRhamMap X)
  have h1 : e 1 = 1 := by
    have h := deRhamMap_mul 1 (e.symm 1)
    rw [one_mul] at h
    rw [← mul_one (e 1), ← e.apply_symm_apply 1]
    exact h.symm
  refine ⟨AlgEquiv.ofLinearEquiv e h1 deRhamMap_mul,
    fun f q => congrArg Subtype.val (deRhamMap_apply f q), fun f => ?_, fun f q => ?_⟩
  · change deRhamMap X (X.globalDifferential.d f) = DeRhamForms.d _ _ (deRhamMap X f)
    induction f using globalForms_induction with
    | hadd f f' hf hf' => rw [map_add, map_add, map_add, map_add, hf, hf']
    | hgr q f hf =>
      rw [deRhamMap_of_mem hf, DeRhamForms.d_of]
      refine (deRhamMap_of_mem (ChartAtlas.extD_mem_gr hf)).trans ?_
      exact congrArg _ (Subtype.ext (extDeriv_form f.2 q).symm)
  · refine mem_gr_iff.trans (forall_congr' fun p => ?_)
    rw [← deRhamMap_apply, neg_neg, Ne, Ne, Nat.cast_inj]
    rfl

end Published3.Links.GluedAtlas
