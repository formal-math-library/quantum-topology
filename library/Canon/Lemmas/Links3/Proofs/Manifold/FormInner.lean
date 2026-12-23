import Canon.Lemmas.Links3.Proofs.Manifold.CoexactForms
import Canon.Lemmas.Links3.Proofs.Manifold.GlobalIntegral
import Canon.Lemmas.Links3.Proofs.Manifold.WedgeOfForms
import Canon.Published3.Manifold.FormInner

/-!
# The scalar product of global forms

In the proof of the Hodge-Riemann relations a star operator on the global forms of an atlas gives a
scalar product of forms.  If it is the Hodge star of a metric on the manifold glued from the charts,
as for the star operators of a Kähler form, then this is the official inner product of forms.

## Main results

* `Published3.Links.FormInner.core_inner_eq`: the scalar product of a Hodge star.
* `Published3.Links.FormInner.exists_metric_core_inner_eq`: the scalar product of a Kähler form.
-/

open HodgeRiemann Module Bundle
open scoped Manifold ContDiff

noncomputable section

namespace Published3.Links.FormInner

open CoordinateForms GluedAtlas CoexactForms

variable {ι : Type} [Fintype ι] {d : ℕ} {X : ChartAtlas ι d}

/-- **The scalar products agree**: if a star operator is in every degree `k` the Hodge star of a
metric `G` on the glued manifold, times `(-1) ^ (k (k + 1) / 2)`, then its scalar product of global
forms is the inner product of these forms for `G`. -/
theorem core_inner_eq {S : HodgeStar X}
    {G : ContMDiffRiemannianMetric 𝓘(ℝ, Fin d → ℂ) ∞ (Fin d → ℂ)
      (fun x : Space X => TangentSpace 𝓘(ℝ, Fin d → ℂ) x)}
    (hS : ∀ {k l : ℕ} (_ : k + l = 2 * d), ∀ b ∈ X.globalGr k, form (S.star b) l =
      hodgeSign k • Manifold.hodgeStar G (complexOrientation X) l (form b k))
    {k : ℕ} (a b : S.Smooth k) : (S.core k).inner a b =
      formInner G (complexOrientation X) (form (S.toForm k a) k) (form (S.toForm k b) k) := by
  have hd : finrank ℝ (Fin d → ℂ) = 2 * d := by
    rw [finrank_eq_card_basis (coordBasis d)]
    simp [mul_comm]
  have hb := S.toForm_mem b
  let f : ι → (Fin d → ℂ) → Form d := S.toForm k a * (hodgeSign k • S.star (S.toForm k b))
  have hf : X.IsGlobal f := X.globalForms.mul_mem (S.toForm_mem a).1
    (X.globalForms.smul_mem (S.star_mem k _ hb).1 _)
  have h0 : (S.core k).inner a b = X.integral f := by
    rw [show f = hodgeSign k • (S.toForm k a * S.star (S.toForm k b)) from mul_smul_comm _ _ _,
      X.integral_smul]
    rfl
  rw [h0]
  obtain hk | hk := le_or_gt k (2 * d)
  · have hl : k + (2 * d - k) = 2 * d := Nat.add_sub_cancel' hk
    have h1 : form (X := X) f (k + (2 * d - k)) = Manifold.wedgeForms (form (S.toForm k a) k)
        (Manifold.hodgeStar G (complexOrientation X) (2 * d - k) (form (S.toForm k b) k)) := by
      funext x
      refine (alternating_mul ((S.toForm_mem a).2 (index x) _) (Submodule.smul_mem _ _
        ((S.star_mem k _ hb).2 (index x) _))).trans (congrArg (Manifold.wedgeAt _) ?_)
      refine (map_smul (alternating (2 * d - k)) _ _).trans ?_
      refine (congrArg (hodgeSign k • ·) (congrFun (hS hl _ hb) x)).trans ?_
      exact (smul_smul _ _ _).trans ((congrArg (· • _) (hodgeSign_mul_self k)).trans (one_smul _ _))
    have h2 : ∀ m, m = 2 * d → X.integral f =
        Manifold.integral 𝓘(ℝ, Fin d → ℂ) (complexOrientation X) (form (X := X) f m) := by
      rintro _ rfl
      exact integral_eq hf
    rw [h2 _ hl, h1, ← hd]
    rfl
  · have h1 : S.toForm k a = 0 := funext fun σ => funext fun z => HodgeRiemann.Form.ext fun s =>
      (S.toForm_mem a).2 σ z s ((Form.card_le_two_mul s).trans_lt hk).ne
    rw [formInner, Manifold.integral, dif_neg (by omega), show f = (0 : ℝ) • f by simp [f, h1],
      X.integral_smul, zero_mul]

/-- **The scalar product of a Kähler form**: the star operators of a global form `w` give the inner
product of forms for a metric on the glued manifold, the metric `w (u, i v)`. -/
theorem exists_metric_core_inner_eq (P : StarField X) {w : ι → (Fin d → ℂ) → Form d}
    (hw : X.IsGlobal w) (hP : ∀ σ z, Form.IsStarAt (w σ z) (P.star σ z).toLinearMap) :
    ∃ G : ContMDiffRiemannianMetric 𝓘(ℝ, Fin d → ℂ) ∞ (Fin d → ℂ)
      (fun x : Space X => TangentSpace 𝓘(ℝ, Fin d → ℂ) x), IsMetricOf G w ∧
      ∀ {k : ℕ} (a b : P.toHodgeStar.Smooth k), (P.toHodgeStar.core k).inner a b =
        formInner G (complexOrientation X) (form (P.toHodgeStar.toForm k a) k)
          (form (P.toHodgeStar.toForm k b) k) := by
  choose g hg using fun σ => KahlerHodgeStar.exists_metric (hw.1 σ) fun z =>
    (hP σ z).imp fun _ h => h.1
  obtain ⟨G, hG⟩ := exists_metric_glued g fun σ τ z hz u v => by
    rw [hg, hg, alternating_trans hw hz]
  refine ⟨G, fun σ z u v => (hG σ z u v).trans (hg σ z u v), core_inner_eq fun {k l} hkl b hb =>
    funext fun x => ?_⟩
  have h1 := StatementNotions.AxelrodSinger.hodgeStar_pullback_of_inner_eq
    (hG (index x) (chart X (index x) x)) (preserves_param (index x) _) l (form b k)
  rw [show Manifold.pullback _ _ (param X (index x)) (form b k) =
    fun z => alternating k (b (index x) z) from funext fun z => pullback_form hb.1] at h1
  have h2 := KahlerHodgeStar.alternating_of_isStarAt (hP (index x) (chart X (index x) x))
    (hg (index x) _) hkl (b (index x))
  rw [h1, ← apply_eq_pullback] at h2
  exact h2

end Published3.Links.FormInner
