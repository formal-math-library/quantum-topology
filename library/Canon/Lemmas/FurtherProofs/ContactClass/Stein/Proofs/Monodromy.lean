/-
The monodromy of a Lefschetz function.
-/
import Canon.Lemmas.FurtherProofs.ContactClass.Stein.BindingTube
import Canon.Lemmas.FurtherProofs.ContactClass.Stein.CutOrientation
import Canon.Lemmas.FurtherProofs.ContactClass.Stein.CutScale
import Canon.Lemmas.FurtherProofs.ContactClass.Stein.FlowExistence
import Canon.Lemmas.FurtherProofs.ContactClass.Stein.Proofs.CutCoordinate
import Canon.Lemmas.FurtherProofs.ContactClass.Stein.Proofs.CutPieces
import Canon.Lemmas.FurtherProofs.ContactClass.Stein.TwistMonodromy
import Canon.Lemmas.FurtherProofs.ContactClass.Stein.ZeroFibre

/-!
# The monodromy of a Lefschetz function

The open book that a Lefschetz function on a Stein domain cuts out on the boundary has a cut
trivialisation, so its monodromy is a product of positive twists.

## Main results

* `FurtherProofs.ContactClass.LefschetzFlow.isCutTrivialisation`
* `FurtherProofs.ContactClass.IsLefschetzFunction.exists_hasPositiveMonodromy`
-/

open scoped Manifold ContDiff
open Set Module Manifold3

noncomputable section

namespace FurtherProofs.ContactClass

open LefschetzFlow

variable {V : Type*} [TopologicalSpace V] [T2Space V] [ChartedSpace (ℂ × ℂ) V]
  [IsManifold 𝓘(ℂ, ℂ × ℂ) ω V] {ρ : V → ℝ} {c : ℝ} {F : V → ℂ} {C : Finset V}
  {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [Nonempty M] {ι : M → V}
  {o : Manifold.Orientation (𝓡 3) M} {n : ℕ} {L : Knot.Link (𝓡 3) M n} {π : M → ℂ}

/-- The transport along a Lefschetz flow is a cut trivialisation of the open book on the
boundary. -/
theorem LefschetzFlow.isCutTrivialisation {f : LefschetzFlow ρ c F C} {k s δ : ℝ}
    (hρ : IsSteinFillable.IsSteinDomain ρ c)
    (hF : IsLefschetzFunction ρ c F C) (hι : IsLevelMap ρ c ι)
    (hframe : ∀ y (b : Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 3)))) ℝ
      (TangentSpace (𝓡 3) y)), b.orientation = o.toFun y → IsSteinFillable.IsBoundaryFrame
        (fun n => (show ℝ from mfderiv 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℝ) ρ (ι y) n))
        fun j => (show ℂ × ℂ from mfderiv (𝓡 3) 𝓘(ℝ, ℂ × ℂ) ι y
          (b (finCongr finrank_euclideanSpace_fin.symm j))))
    (hπ : ∀ x, π x = F (ι x) / (‖F (ι x)‖ : ℂ))
    (hL : L.carrier = {x | F (ι x) = 0}) {T : Knot.Tube L}
    (hT : ∀ i (q : ℝ × ℂ), ‖F (ι (T i q))‖ < f.depth ∧
      ∀ u : ℝ, ι (T i (q.1, (Circle.exp u : ℂ) * q.2)) = f.turn (Circle.exp u) (ι (T i q)))
    (h : f.IsCutScale k s δ) :
    IsCutTrivialisation o L π T (2 * k) δ (fun p : C => (F p).arg)
      (fun p => f.cutTorus ι k p) (fun p => f.cutAnnulus ι k p) (fun p => f.cutCoord k s p)
      (fun y => f.page ι (ι y)) (f.turnField ι) := by
  have hmem : ∀ x, x ∉ L.carrier → F (ι x) ≠ 0 := fun x hx h0 => hx (by rw [hL]; exact h0)
  have hray : ∀ x, F (ι x) ≠ 0 → F (ι x) = ‖F (ι x)‖ * π x := fun x hx => by
    rw [hπ, mul_div_cancel₀ _ (by exact_mod_cast norm_ne_zero_iff.2 hx)]
  have hpage : ∀ x, F (ι x) ≠ 0 → (π x = -1 ↔ F (ι x) = -(‖F (ι x)‖ : ℂ)) := fun x hx => by
    constructor
    · intro h1
      rw [hray x hx, h1]
      simp
    · intro h1
      rw [hπ, h1]
      have : (‖F (ι x)‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.2 hx
      rw [norm_neg, Complex.norm_real, norm_norm]
      field_simp
  exact
  { speed_pos := mul_pos two_pos h.scale_pos
    width_pos := h.width_pos
    abs_add_lt := fun p => h.abs_arg_add_lt p p.2
    le_abs_sub := fun p q hpq => h.le_abs_sub p p.2 q q.2 fun h' => hpq (Subtype.ext h')
    contMDiffOn_torus := fun p => contMDiffOn_cutTorus hρ hF hι h p.2
    injective_mfderiv_torus := fun p q hq => injective_mfderiv_cutTorus hρ hF hι h p.2 hq.2
    torus_eq_iff := fun p a a' ζ hζ ζ' hζ' => cutTorus_eq_iff hρ hF hι h p.2 hζ hζ'
    angle_torus := fun p a ζ hζ => by
      obtain ⟨h1, h2⟩ := apply_cutTorus hρ hF hι h p.2 a hζ
      have h3 : (‖F (ι (f.cutTorus ι k p (a, ζ)))‖ : ℂ) ≠ 0 := by
        exact_mod_cast (f.depth_pos.trans_le h1).ne'
      rw [hπ]
      conv_lhs => rw [h2]
      rw [norm_mul, Complex.norm_real, norm_norm, Circle.norm_coe, mul_one,
        mul_div_cancel_left₀ _ h3]
    torus_notMem := fun p a ζ hζ hmem => by
      obtain ⟨i, q, -, hq⟩ := mem_iUnion.1 hmem
      have h1 := (hT i q).1
      rw [hq] at h1
      exact h1.not_ge (apply_cutTorus hρ hF hι h p.2 a hζ).1
    isTwistAnnulus := fun p =>
      { contMDiffOn := contMDiffOn_cutAnnulus hρ hF hι h p.2
        injOn := injOn_cutAnnulus hρ hF hι h p.2
        mapsTo := fun z hz => by
          obtain ⟨h1, h2⟩ := apply_cutAnnulus hρ hF hι h p.2 hz.1 hz.2
          exact ⟨(hpage _ h1).2 h2, fun h3 => h1 (by rw [hL] at h3; exact h3)⟩
        injective_mfderiv := fun z hz hz' => injective_mfderiv_cutAnnulus hρ hF hι h p.2 hz hz'
        orientation_eq := fun z hz hz' b h0 h1 h2 =>
          orientation_cutAnnulus hρ hF hι hframe hπ h p.2 hz hz' b h0 h1 h2
        nonempty_closure_inter := fun q hq =>
          nonempty_closure_inter_cutAnnulus hρ hF hι hπ hL h p.2 hq }
    contDiffOn_coord := fun p => contDiffOn_cutCoord hF h p.2
    coord_add := fun p b ζ => cutCoord_add f b ζ
    coord_I := fun p b w hw => cutCoord_mul_I hρ h p.2 b hw
    norm_coord := fun p b ζ hζ hζ' => by
      have h1 := abs_lt.1 (norm_cutCoord h p.2 b hζ)
      have h2 := abs_le.1 hζ'
      constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
    transport_torus := fun p a ζ hζ hζ0 => page_cutTorus hρ hF hι h p.2 a hζ hζ0
    exists_torus_eq := fun p x hx r hr hx' z hz hz' e => by
      have hFx := hmem x fun h' => hx (Or.inl h')
      refine exists_cutTorus_eq hρ hF hι h p.2 hFx (fun h' => hx (Or.inr h')) hr ?_ hz hz' e
      rw [← hx']
      exact hray x hFx
    transport_self := fun x hx hx' => page_self hρ hF hι (hmem x hx) ((hpage x (hmem x hx)).1 hx')
    contMDiffAt_transport := fun x hx =>
      contMDiffAt_page_comp hρ hF hι (hmem x fun h' => hx (Or.inl h')) fun h' => hx (Or.inr h')
    contMDiffOn_field := contMDiffOn_turnField hρ hF hι hL hT
    field_tube := fun i q _ => turnField_tube hρ hι hL hT i q
    mfderiv_angle := fun x hx =>
      mfderiv_angle_turnField hρ hF hι hπ (hmem x fun h' => hx (Or.inl h'))
        fun h' => hx (Or.inr h')
    mfderiv_transport := fun x hx =>
      mfderiv_page_turnField hρ hF hι (hmem x fun h' => hx (Or.inl h')) fun h' => hx (Or.inr h') }

/-- **The open book of a Lefschetz function has a cut trivialisation.** -/
theorem IsLefschetzFunction.exists_isCutTrivialisation
    (hρ : IsSteinFillable.IsSteinDomain ρ c)
    (hF : IsLefschetzFunction ρ c F C) (hι : IsLevelMap ρ c ι)
    (hframe : ∀ y (b : Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 3)))) ℝ
      (TangentSpace (𝓡 3) y)), b.orientation = o.toFun y → IsSteinFillable.IsBoundaryFrame
        (fun n => (show ℝ from mfderiv 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℝ) ρ (ι y) n))
        fun j => (show ℂ × ℂ from mfderiv (𝓡 3) 𝓘(ℝ, ℂ × ℂ) ι y
          (b (finCongr finrank_euclideanSpace_fin.symm j))))
    (hπ : ∀ x, π x = F (ι x) / (‖F (ι x)‖ : ℂ))
    (hL : L.carrier = {x | F (ι x) = 0}) (hbook : IsSupportingOpenBook.IsOpenBook o L π) :
    ∃ (T : Knot.Tube L) (a δ : ℝ) (θ : C → ℝ) (U : C → ℝ × ℂ → M) (A : C → ℂ → M)
      (γ : C → ℝ × ℂ → ℂ) (τ : M → M) (v : (x : M) → TangentSpace (𝓡 3) x),
      T.PreservesOrientation o ∧ (∀ i t (w : ℂ), w ≠ 0 → π (T i (t, w)) = w / (‖w‖ : ℂ)) ∧
        IsCutTrivialisation o L π T a δ θ U A γ τ v := by
  have hF0 : ∀ x, F x = 0 → x ∉ C := fun x hx hC =>
    Complex.slitPlane_ne_zero (hF.mem_slitPlane x hC) hx
  obtain ⟨Z⟩ := nonempty_zeroFibreTube hρ.1 hρ.2.1 hF.contMDiff
    (fun x hx hxc => hF.surjective x (hF0 x hx) hxc) fun x hx hxc => by
      obtain ⟨v, hv, hv'⟩ := hF.outward x hxc
      exact ⟨v, hv.trans hx, hv'⟩
  obtain ⟨f⟩ := nonempty_lefschetzFlow hρ hF Z
  obtain ⟨k, s, δ, h⟩ := exists_isCutScale hρ hF f
  obtain ⟨T, hTo, hTπ, hT⟩ := f.tube.exists_tube hρ hF hι hπ hL hbook f.depth_pos
  exact ⟨T, _, _, _, _, _, _, _, _, hTo, hTπ, isCutTrivialisation hρ hF hι hframe hπ hL
    (fun i q => (hT i q).2) h⟩

/-- **The monodromy of a Lefschetz function is positive.** -/
theorem IsLefschetzFunction.exists_hasPositiveMonodromy [CompactSpace M]
    (hρ : IsSteinFillable.IsSteinDomain ρ c)
    (hF : IsLefschetzFunction ρ c F C) (hι : IsLevelMap ρ c ι)
    (hframe : ∀ y (b : Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 3)))) ℝ
      (TangentSpace (𝓡 3) y)), b.orientation = o.toFun y → IsSteinFillable.IsBoundaryFrame
        (fun n => (show ℝ from mfderiv 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℝ) ρ (ι y) n))
        fun j => (show ℂ × ℂ from mfderiv (𝓡 3) 𝓘(ℝ, ℂ × ℂ) ι y
          (b (finCongr finrank_euclideanSpace_fin.symm j))))
    (hπ : ∀ x, π x = F (ι x) / (‖F (ι x)‖ : ℂ))
    (hL : L.carrier = {x | F (ι x) = 0}) (hbook : IsSupportingOpenBook.IsOpenBook o L π) :
    ∃ (T : Knot.Tube L) (H : ℝ → M ≃ₘ⟮𝓡 3, 𝓡 3⟯ M), T.PreservesOrientation o ∧
      (∀ i t (w : ℂ), w ≠ 0 → π (T i (t, w)) = w / (‖w‖ : ℂ)) ∧
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 3) ∞ (fun p : ℝ × M => H p.1 p.2) ∧
      (∀ s t x, H (s + t) x = H s (H t x)) ∧
      HeegaardFloer.IsContactDiagram.IsPageTurn L π (fun t => (H t).toHomeomorph) ∧
      (∀ i (p : ℝ × ℂ), ‖p.2‖ ≤ 1 → ∀ u : ℝ,
        H u (T i p) = T i (p.1, (Circle.exp u : ℂ) * p.2)) ∧
      HasPositiveMonodromy o L π (fun t => (H t).toHomeomorph) := by
  have hπs : ∀ x ∉ L.carrier, ContMDiffAt (𝓡 3) 𝓘(ℝ, ℂ) ∞ π x := fun x hx => by
    have hFx : F (ι x) ≠ 0 := fun h0 => hx (by rw [hL]; exact h0)
    have h1 : ContMDiffAt (𝓡 3) 𝓘(ℝ, ℂ) ∞ (fun x => F (ι x)) x :=
      (hF.contMDiff.comp hι.contMDiff).contMDiffAt
    have h2 : ContDiffAt ℝ ∞ (fun z : ℂ => ‖z‖⁻¹ • z) (F (ι x)) :=
      ((contDiffAt_norm ℝ hFx).inv (norm_ne_zero_iff.2 hFx)).smul contDiffAt_id
    refine (ContMDiffAt.comp (g := fun z : ℂ => ‖z‖⁻¹ • z) x h2.contMDiffAt
      h1).congr_of_eventuallyEq (Filter.Eventually.of_forall fun y => ?_)
    rw [hπ, Function.comp_apply, Complex.real_smul, Complex.ofReal_inv, div_eq_inv_mul]
  obtain ⟨T, a, δ, θ, U, A, γ, τ, v, hTo, hTπ, h⟩ :=
    hF.exists_isCutTrivialisation hρ hι hframe hπ hL hbook
  obtain ⟨H, hH⟩ := h.exists_hasPositiveMonodromy hπs
  exact ⟨T, H, hTo, hTπ, hH⟩

end FurtherProofs.ContactClass
