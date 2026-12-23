/-
Diffeomorphisms of products of spheres and closed 1-morphisms.
-/
import Canon.Lemmas.Bordism.Torus.BaseBirth

/-!
# Diffeomorphisms of products of spheres

A diffeomorphism between two products of spheres, together with a dilation of the line that may
reverse it, carries the closed 1-morphism of one structure to that of another, so that their values
are invertible together.

## Main results

* `FurtherTheorems.TorusFrames.exists_piZero_mk_cell_eq`: the closed 1-morphisms.
* `FurtherTheorems.TorusFrames.axisInvertible_iff_of_diffeomorph`: their values.
-/

noncomputable section

open Bundle Set Function CategoryTheory HigherCat HigherCat.TwoFold HigherBord HigherBord.Torus
open scoped ContDiff

namespace FurtherTheorems.TorusFrames

variable {ι κ : Type} [Fintype ι] [Fintype κ] {a : ι → ℕ} {b : κ → ℕ} {X : Type}
  [TopologicalSpace X] {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {E : X → Type}
  [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)] [∀ x, TopologicalSpace (E x)]
  [TopologicalSpace (TotalSpace F E)] [FiberBundle F E] [VectorBundle ℝ F E] {n : ℕ}
  {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} (1 + 1)}
  {Z : (symmMonoidalFun (PBordStrGamma F E n (1 + 1)) C).Obj}
  {N : StructuredSubset F E n (LineSpace a)} {N' : StructuredSubset F E n (LineSpace b)}
  {g : ((i : ι) → Fin (a i + 1) → ℝ) → (i : κ) → Fin (b i + 1) → ℝ}
  {h : ((i : κ) → Fin (b i + 1) → ℝ) → (i : ι) → Fin (a i + 1) → ℝ} {ε : ℝ}

/-- **Diffeomorphisms of products of spheres** carry closed 1-morphisms to closed 1-morphisms. -/
theorem exists_piZero_mk_cell_eq (hN : N.carrier = sphereProd a ×ˢ univ)
    (hN' : N'.carrier = sphereProd b ×ˢ univ) (hg : ContDiff ℝ ∞ g) (hh : ContDiff ℝ ∞ h)
    (hgM : MapsTo g (sphereProd a) (sphereProd b)) (hhM : MapsTo h (sphereProd b) (sphereProd a))
    (hhg : LeftInvOn h g (sphereProd a)) (hgh : LeftInvOn g h (sphereProd b)) (hε : ε ≠ 0)
    (hstr : ∀ (v u : LineSpace a) (hv : v ∈ N.carrier) (hu : u ∈ tangentSpace N.carrier v)
      (hv' : ((g v.1, ε * v.2) : LineSpace b) ∈ N'.carrier)
      (hu' : ((fderiv ℝ g v.1 u.1, ε * u.2) : LineSpace b) ∈
        tangentSpace N'.carrier (g v.1, ε * v.2)),
      N'.total ⟨_, hv'⟩ ⟨_, hu'⟩ = N.total ⟨v, hv⟩ ⟨u, hu⟩)
    {s : LineSpace a → ℝ} (hs : ContDiff ℝ ∞ s) {s' : LineSpace b → ℝ} (hs' : ContDiff ℝ ∞ s')
    (hss' : ∀ v ∈ N.carrier, s' (g v.1, ε * v.2) = s v) {m e : ℝ} {I : Cuts 1 0}
    (hf : N.Fits (fun v => ![s v, affineFun (m * ε) e v.2]) I) :
    ∃ hf' : N'.Fits (fun v => ![s' v, affineFun m e v.2]) I,
      SSet.π₀.mk (N.cell _ (contDiff_pair hs (contDiff_affineFun.comp contDiff_snd)) I hf) =
        SSet.π₀.mk (N'.cell _ (contDiff_pair hs' (contDiff_affineFun.comp contDiff_snd)) I
          hf') := by
  have hd : ∀ v u : LineSpace a, fderiv ℝ (fun v => ((g v.1, ε * v.2) : LineSpace b)) v u =
      (fderiv ℝ g v.1 u.1, ε * u.2) := fun v u => by
    have h1 : HasFDerivAt (fun v : LineSpace a => ((g v.1, ε * v.2) : LineSpace b))
        (((fderiv ℝ g v.1).comp (ContinuousLinearMap.fst ℝ _ ℝ)).prod
          (ε • ContinuousLinearMap.snd ℝ _ ℝ)) v :=
      ((hg.differentiable (by simp) v.1).hasFDerivAt.comp v hasFDerivAt_fst).prodMk
        (hasFDerivAt_snd.const_mul ε)
    rw [h1.fderiv]
    rfl
  exact ⟨_, N.piZero_mk_cell_eq_of_transport N' (h := fun v => (h v.1, ε⁻¹ * v.2))
    ((hg.comp contDiff_fst).prodMk (contDiff_const.mul contDiff_snd))
    ((hh.comp contDiff_fst).prodMk (contDiff_const.mul contDiff_snd))
    (fun v hv => hN' ▸ ⟨hgM (hN ▸ hv : v ∈ sphereProd a ×ˢ univ).1, mem_univ _⟩)
    (fun v hv => hN ▸ ⟨hhM (hN' ▸ hv : v ∈ sphereProd b ×ˢ univ).1, mem_univ _⟩)
    (fun v hv => Prod.ext (hhg (hN ▸ hv : v ∈ sphereProd a ×ˢ univ).1)
      (inv_mul_cancel_left₀ hε _))
    (fun v hv => Prod.ext (hgh (hN' ▸ hv : v ∈ sphereProd b ×ˢ univ).1)
      (mul_inv_cancel_left₀ hε _))
    (fun v u ⟨u', hu'⟩ hu => by
      obtain rfl : u' = _ := hu.trans (hd _ _)
      exact hstr v u v.2 u.2 _ _)
    _ _ (fun v hv => by simp [hss' v hv, affineFun, mul_assoc]) hf⟩

/-- **Diffeomorphisms of products of spheres** keep invertible values. -/
theorem axisInvertible_iff_of_diffeomorph (hC : IsSymmetricMonoidalComplete C)
    (hN : N.carrier = sphereProd a ×ˢ univ) (hN' : N'.carrier = sphereProd b ×ˢ univ)
    (hg : ContDiff ℝ ∞ g) (hh : ContDiff ℝ ∞ h) (hgM : MapsTo g (sphereProd a) (sphereProd b))
    (hhM : MapsTo h (sphereProd b) (sphereProd a)) (hhg : LeftInvOn h g (sphereProd a))
    (hgh : LeftInvOn g h (sphereProd b)) (hε : ε ≠ 0)
    (hstr : ∀ (v u : LineSpace a) (hv : v ∈ N.carrier) (hu : u ∈ tangentSpace N.carrier v)
      (hv' : ((g v.1, ε * v.2) : LineSpace b) ∈ N'.carrier)
      (hu' : ((fderiv ℝ g v.1 u.1, ε * u.2) : LineSpace b) ∈
        tangentSpace N'.carrier (g v.1, ε * v.2)),
      N'.total ⟨_, hv'⟩ ⟨_, hu'⟩ = N.total ⟨v, hv⟩ ⟨u, hu⟩) :
    AxisInvertible Z N ↔ AxisInvertible Z N' := by
  refine ⟨fun hZ s' hs' m e I _ hm hI => ?_, fun hZ s hs m e I hf hm hI => ?_⟩
  · have hs : ContDiff ℝ ∞ fun v : LineSpace a => s' (g v.1, ε * v.2) :=
      hs'.comp ((hg.comp contDiff_fst).prodMk (contDiff_const.mul contDiff_snd))
    have hI' : Between (fun v : LineSpace a => s' (g v.1, ε * v.2)) I := fun v hv =>
      hI _ ⟨hgM hv.1, mem_univ _⟩
    have hf := fits_affine N hN hs (e := e) (mul_ne_zero hm hε) hI'
    obtain ⟨_, key⟩ := exists_piZero_mk_cell_eq hN hN' hg hh hgM hhM hhg hgh hε hstr hs hs'
      (fun _ _ => rfl) hf
    exact (invHor_congr hC key).1 (hZ _ hs _ e I hf (mul_ne_zero hm hε) hI')
  · obtain ⟨m, rfl⟩ : ∃ m', m = m' * ε := ⟨m / ε, (div_mul_cancel₀ m hε).symm⟩
    have hs' : ContDiff ℝ ∞ fun v : LineSpace b => s (h v.1, ε⁻¹ * v.2) :=
      hs.comp ((hh.comp contDiff_fst).prodMk (contDiff_const.mul contDiff_snd))
    obtain ⟨_, key⟩ := exists_piZero_mk_cell_eq hN hN' hg hh hgM hhM hhg hgh hε hstr hs hs'
      (fun v hv => congrArg s (Prod.ext (hhg (hN ▸ hv : v ∈ sphereProd a ×ˢ univ).1)
        (inv_mul_cancel_left₀ hε _))) hf
    exact (invHor_congr hC key).2 (hZ _ hs' m e I _ (left_ne_zero_of_mul hm) fun v hv =>
      hI _ ⟨hhM hv.1, mem_univ _⟩)

end FurtherTheorems.TorusFrames
