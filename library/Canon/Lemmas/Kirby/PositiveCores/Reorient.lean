/-
Changes of the data of a surgery that keep the map of the exterior.
-/
import Canon.Kirby.SurgeryMeridian
import Canon.Lemmas.Kirby.TubeTrace
import Canon.Lemmas.Manifold3.SolidTorusGluing
import Canon.Manifold3.SurgeryMap

/-!
# Changes of the data of a surgery exterior

A surgery map with coefficients `0 / 1` is the map of the exterior of a surgery on the framed
link.  The data of an exterior are carried along orientation-preserving diffeomorphisms of the
manifold, and a reversal of some components of the link keeps the map of the exterior while it
turns the positive meridians of these components around.

## Main results

* `Manifold3.IsSurgeryMap.isSurgeryExterior`: a surgery map with coefficients `0 / 1` exhibits
  surgery on the framed link.
* `Manifold3.IsSurgeryMap.reorient`: it is one for the link with some components reversed.
* `Manifold3.IsSurgeryMap.exists_positiveMeridian_homotopic`: the images of the meridian circle
  and of the positive meridian are homotopic.
* `Kirby.IsSurgeryExterior.comp_diffeomorph`: the data follow a diffeomorphism.
* `Kirby.IsSurgeryExterior.exists_reorient`: the data of the link with some components reversed.
-/

open scoped Manifold ContDiff
open Metric Set

noncomputable section

variable {n : ℕ}

namespace Manifold3

variable {L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n} {T : Knot.Tube L}
  {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M}
  {φ : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → M}

/-- A surgery map with coefficients `0 / 1` exhibits its manifold as the result of surgery on
the link framed by the parallels of the tube. -/
theorem IsSurgeryMap.isSurgeryExterior
    (hφ : IsSurgeryMap (Manifold.sphereOrientation 3) T 0 1 o φ) {f : Fin n → ℤ}
    (hf : ∀ i, (T.corePair i).sphereLinkingNumber 0 1 = f i) :
    Kirby.IsSurgeryExterior ⟨L, f⟩ T M o φ := by
  obtain ⟨hM, -, h, r, s, he, hes, ⟨oU, hoU, hoe⟩, hhs, hho, hcov, hdet, hglue, -, -⟩ := hφ
  have hbh : ∀ i x, Function.Bijective (mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (h i) x) := fun i x =>
    SurgeryData.bijective_mfderiv_of_preservesAt (hho i x)
  obtain ⟨K, T', hT'⟩ := SurgeryData.exists_tube he.isEmbedding hhs hbh hdet hglue
  obtain ⟨E, hE⟩ := Kirby.Trace.exists_homeomorph_boundary_tube T
    (SurgeryData.isDehnSurgeryVia T' hT' he.isEmbedding hhs hbh hcov hdet hglue)
  have hcompl : ∀ x, x ∉ T.closedTube → x ∈ L.complement := fun x hx =>
    SurgeryData.exterior_subset_complement T fun h' =>
      hx (by rw [Knot.Tube.closedTube_eq]; exact Or.inl h')
  refine ⟨hf, ⟨E, fun x hx => hE ⟨x, hx⟩⟩, fun x hx => ?_, fun x hx => ?_⟩
  · exact (Manifold.contMDiffAt_of_eq_on_opens hes (fun _ => rfl)
      ⟨x, hcompl x hx⟩).contMDiffWithinAt
  · exact Manifold.Orientation.preservesAt_of_eq_on_opens hoU hoe (hes.of_le (by simp))
      (fun _ => rfl) ⟨x, hcompl x hx⟩

end Manifold3

namespace Knot.Tube

variable {L : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n}

/-- Composition with the half-turn of the solid torus does not affect orientation. -/
theorem preserves_comp_halfTurn_iff (T : Tube L) (i : Fin n)
    (o : Manifold.Orientation (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) :
    (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℂ) Manifold3.stdOrientationRealComplex).Preserves o
        (fun p => T i (halfTurn p)) ↔
      (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℂ) Manifold3.stdOrientationRealComplex).Preserves o
        (T i) := by
  set A := Manifold3.angleChange (-1) 0 0 (-1)
  have hA : ∀ x, A x = halfTurn x := fun x => by
    rw [halfTurn_apply]; exact Manifold3.angleChange_neg_one_neg_one x
  have key : ∀ f : ℝ × ℂ → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1,
      MDifferentiable 𝓘(ℝ, ℝ × ℂ) (𝓡 3) f →
      (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℂ) Manifold3.stdOrientationRealComplex).Preserves o
        f →
      (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℂ) Manifold3.stdOrientationRealComplex).Preserves o
        (f ∘ A) := fun f hf hp x =>
    (hp _).comp (Manifold3.preservesAt_angleChange (by norm_num) x) (hf _)
      A.differentiableAt.mdifferentiableAt
  have hd := (T.contMDiff_self i).mdifferentiable (by simp)
  have hfun : (fun p => T i (halfTurn p)) = T i ∘ A := funext fun p => congrArg (T i) (hA p).symm
  rw [hfun]
  refine ⟨fun h => ?_, key _ hd⟩
  have h2 := key _ (hd.comp A.differentiable.mdifferentiable) h
  rwa [show (T i ∘ A) ∘ A = T i from funext fun p => by
    simp only [Function.comp_apply, hA, halfTurn_halfTurn]] at h2

/-- The positive meridian of a tube that is `T` reflected by half-turns is that of `T`, turned
around at the reflected components. -/
theorem positiveMeridian_eq_of_forall_flipCLE {ε : Fin n → Bool} {T : Tube L}
    {T' : Tube (L.reorient ε)} (hT : ∀ k p, T' k p = T k (flipCLE (ε k) p)) (i : Fin n)
    (z : Circle) :
    T'.positiveMeridian i z = T.positiveMeridian i (bif ε i then z⁻¹ else z) := by
  classical
  cases hi : ε i
  · have hfun : (T' i : ℝ × ℂ → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) = T i :=
      funext fun p => by rw [hT, hi, flipCLE_false]
    have hiff : (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℂ)
        Manifold3.stdOrientationRealComplex).Preserves (Manifold.sphereOrientation 3) (T' i) ↔
      (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℂ)
        Manifold3.stdOrientationRealComplex).Preserves (Manifold.sphereOrientation 3) (T i) :=
      iff_of_eq (congrArg _ hfun)
    simp only [positiveMeridian, ContinuousMap.coe_mk, cond_false, hT, hi, flipCLE_false]
    exact if_congr hiff rfl rfl
  · have hfun : (T' i : ℝ × ℂ → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) =
        fun p => T i (halfTurn p) :=
      funext fun p => by rw [hT, hi]; rfl
    have hiff : (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℂ)
        Manifold3.stdOrientationRealComplex).Preserves (Manifold.sphereOrientation 3) (T' i) ↔
      (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℂ)
        Manifold3.stdOrientationRealComplex).Preserves (Manifold.sphereOrientation 3) (T i) :=
      (iff_of_eq (congrArg _ hfun)).trans (preserves_comp_halfTurn_iff T i _)
    simp only [positiveMeridian, ContinuousMap.coe_mk, cond_true, hT, hi, flipCLE_true, neg_zero,
      Circle.coe_inv_eq_conj, map_mul, map_ofNat, Complex.conj_conj]
    exact if_congr hiff rfl rfl

end Knot.Tube

namespace Kirby.IsSurgeryExterior

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I 1 M] {o : Manifold.Orientation I M}
  {L : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n}
  {T : Knot.Tube L.toLink} {g : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → M}

/-- The data of an exterior follow an orientation-preserving diffeomorphism of the manifold. -/
theorem comp_diffeomorph {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*}
    [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} {M' : Type*} [TopologicalSpace M']
    [ChartedSpace H' M'] [IsManifold I' 1 M'] {o' : Manifold.Orientation I' M'}
    (hx : IsSurgeryExterior L T M o g) (Φ : M ≃ₘ^∞⟮I, I'⟯ M') (hΦ : o.Preserves o' Φ) :
    IsSurgeryExterior L T M' o' (Φ ∘ g) := by
  obtain ⟨hT, ⟨e, he⟩, hsm, hor⟩ := hx
  have hopen : IsOpen T.closedTubeᶜ := T.isCompact_closedTube.isClosed.isOpen_compl
  refine ⟨hT, ⟨Φ.toHomeomorph.symm.trans e, fun x hx => ?_⟩, Φ.contMDiff.comp_contMDiffOn hsm,
    fun x hx => ?_⟩
  · rw [← he x hx]
    simp
  · exact (hΦ (g x)).comp (hor x hx) (Φ.contMDiff.mdifferentiableAt (by simp))
      ((hsm.contMDiffAt (hopen.mem_nhds hx)).mdifferentiableAt (by simp))

/-- Some components of the link may be reversed, the map of the exterior being kept; the positive
meridians of the reversed components turn around. -/
theorem exists_reorient (hx : IsSurgeryExterior L T M o g) (ε : Fin n → Bool) :
    ∃ T' : Knot.Tube (L.toLink.reorient ε),
      IsSurgeryExterior ⟨L.toLink.reorient ε, L.framing⟩ T' M o g ∧
        ∀ (i : Fin n) (z : Circle),
          T'.positiveMeridian i z = T.positiveMeridian i (bif ε i then z⁻¹ else z) := by
  obtain ⟨hfr, ⟨e, he⟩, hsm, hor⟩ := hx
  let R := T.relabel (Equiv.refl (Fin n)).toEmbedding ε
  let T' : Knot.Tube (L.toLink.reorient ε) := R.copy (L.toLink.reorient ε) fun _ _ => rfl
  have hT : ∀ k p, T' k p =
      (Homeomorph.refl (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))
        (T (Equiv.refl (Fin n) k) (Knot.Tube.flipCLE (ε k) p)) := fun _ _ => rfl
  have hclosed : T'.closedTube = T.closedTube := by
    rw [Knot.Tube.closedTube_eq_image_of_forall_eq (Homeomorph.refl _) (Equiv.refl _) ε hT]
    exact image_id _
  obtain ⟨c, hc, hG⟩ := Trace.isDehnSurgeryVia_boundary_tube T
  obtain ⟨g'', hV⟩ := Manifold3.IsDehnSurgeryVia.exists_of_forall_tube_eq (Homeomorph.refl _)
    (Equiv.refl _) ε hT ⟨c, hc, hG.of_homeomorph_right e.symm⟩
  obtain ⟨e', he'⟩ := Trace.exists_homeomorph_boundary_tube T' hV
  refine ⟨T', ⟨fun k => ?_, ⟨e', fun x hx => ?_⟩, by rw [hclosed]; exact hsm,
    fun x hx => hor x (hclosed ▸ hx)⟩,
    fun i z => Knot.Tube.positiveMeridian_eq_of_forall_flipCLE hT i z⟩
  · exact (Knot.Tube.sphereLinkingNumber_corePair_relabel T _ ε k).trans (hfr k)
  · have hy : x ∈ T.exterior :=
      Knot.Tube.symm_mem_exterior_of_forall_eq (Homeomorph.refl _) (Equiv.refl _) ε hT hx
    have h2 : g x = e.symm (Trace.boundaryMk _
        (Sum.inl ⟨x, (Trace.exterior_tube_arg T).superset hy⟩)) := by
      rw [Homeomorph.eq_symm_apply]
      exact Subtype.ext (he x hy)
    exact (congrArg (fun y => (e' y).1) h2).trans (he' ⟨x, hx⟩)

end Kirby.IsSurgeryExterior


namespace Manifold3

variable {L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n} {T : Knot.Tube L}
  {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M}
  {g : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → M}

/-- A surgery map with coefficients `0 / 1` is one for the link with some components reversed. -/
theorem IsSurgeryMap.reorient (hg : IsSurgeryMap (Manifold.sphereOrientation 3) T 0 1 o g)
    (ε : Fin n → Bool) :
    IsSurgeryMap (Manifold.sphereOrientation 3)
      ((T.relabel (Equiv.refl (Fin n)).toEmbedding ε).copy (L.reorient ε) fun _ _ => rfl)
      0 1 o g := by
  obtain ⟨hM, hT, h, r, s, he, hes, ⟨oU, hoU, hoe⟩, hhs, hho, hcov, hdet, hglue, hinj, hcore⟩ :=
    hg
  have hc : (L.reorient ε).complement = L.complement :=
    TopologicalSpace.Opens.ext (congrArg compl (L.carrier_reorient ε))
  have hflip : ∀ (i : Fin n) (t : ℝ) (w : ℂ), Knot.Tube.flipCLE (ε i) (t, w) =
      (bif ε i then -t else t, bif ε i then (starRingEnd ℂ) w else w) := fun i t w => by
    cases ε i
    · exact Knot.Tube.flipCLE_false _
    · exact Knot.Tube.flipCLE_true _
  have horient : ∀ U : TopologicalSpace.Opens (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1),
      U = L.complement → ∃ oU : Manifold.Orientation (𝓡 3) U,
        oU.Preserves (Manifold.sphereOrientation 3) Subtype.val ∧
          oU.Preserves o fun y : U => g y := by
    rintro U rfl
    exact ⟨oU, hoU, hoe⟩
  refine ⟨hM, fun i => ?_, fun i => h i ∘ Knot.Tube.flipCLE (ε i), r, s, ?_, ?_, ?_,
    fun i => (hhs i).comp (Knot.Tube.flipCLE (ε i)).contDiff.contMDiff, fun i => ?_, ?_, hdet,
    fun i y t u θ hy => ?_, fun i j t t' w w' e => ?_, fun i t => ?_⟩
  · cases hi : ε i
    · refine (iff_of_eq (congrArg _ (funext fun p => ?_))).2 (hT i)
      show T i (Knot.Tube.flipCLE (ε i) p) = T i p
      rw [hi, Knot.Tube.flipCLE_false]
    · refine (iff_of_eq (congrArg _ (funext fun p => ?_))).2
        ((Knot.Tube.preserves_comp_halfTurn_iff T i _).2 (hT i))
      show T i (Knot.Tube.flipCLE (ε i) p) = T i (Knot.Tube.halfTurn p)
      rw [hi]
      rfl
  · rw [hc]
    exact he
  · rw [hc]
    exact hes
  · exact horient _ hc
  · show Manifold.Orientation.Preserves _ o (h i ∘ Knot.Tube.flipCLE (ε i))
    cases ε i
    · refine (iff_of_eq (congrArg _ (funext fun p => ?_))).2 (hho i)
      show h i (Knot.Tube.flipCLE false p) = h i p
      rw [Knot.Tube.flipCLE_false]
    · have hA : (Knot.Tube.flipCLE true : ℝ × ℂ → ℝ × ℂ) = angleChange (-1) 0 0 (-1) :=
        funext fun p => by rw [Knot.Tube.flipCLE_true, angleChange_neg_one_neg_one]
      rw [hA]
      exact fun x => (hho i _).comp (preservesAt_angleChange (by norm_num) x)
        ((hhs i).mdifferentiableAt (by simp))
        (angleChange (-1) 0 0 (-1)).differentiableAt.mdifferentiableAt
  · rw [iUnion_congr fun i => (Knot.Tube.flipCLE (ε i)).surjective.range_comp (h i), hc]
    exact hcov
  · show g y = h i (Knot.Tube.flipCLE (ε i) (t, _))
    have hy' : (y : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) =
        T i (Knot.Tube.flipCLE (ε i) (_, _)) := hy
    rw [hflip] at hy' ⊢
    cases hi : ε i <;> simp only [hi, cond_false, cond_true] at hy' ⊢
    · exact hglue i ⟨y, hc.le y.2⟩ t u θ hy'
    · have hconj : ∀ v : ℝ, (starRingEnd ℂ) (Complex.exp ((u : ℂ) + (v : ℂ) * Complex.I)) =
          Complex.exp ((u : ℂ) + ((-v : ℝ) : ℂ) * Complex.I) := fun v => by
        rw [← Complex.exp_conj]
        simp
      rw [hconj] at hy' ⊢
      refine hglue i ⟨y, hc.le y.2⟩ (-t) u (-θ) (hy'.trans ?_)
      simp only [mul_neg, neg_add_rev]
      congr 2 <;> ring_nf
  · simp only [Function.comp_apply, hflip] at e
    obtain ⟨rfl, hw, k, hk⟩ := hinj _ _ _ _ _ _ e
    cases hi : ε i <;> simp only [hi, cond_false, cond_true] at hw hk
    · exact ⟨rfl, hw, k, hk⟩
    · exact ⟨rfl, (starRingEnd ℂ).injective hw, -k, by push_cast; linarith⟩
  · show h i (Knot.Tube.flipCLE (ε i) (t, 0)) ∉ _
    rw [hflip]
    have : (bif ε i then (starRingEnd ℂ) 0 else (0 : ℂ)) = 0 := by cases ε i <;> simp
    rw [this, hc]
    exact hcore i _

/-- The image of a meridian circle and that of the positive meridian are homotopic in the result
of the surgery. -/
theorem IsSurgeryMap.exists_positiveMeridian_homotopic
    {p q : Fin n → ℤ} (hg : IsSurgeryMap (Manifold.sphereOrientation 3) T p q o g) (i : Fin n) :
    ∃ μ γ : C(Circle, M), (∀ z, μ z = g (T i (0, (z : ℂ)))) ∧
      (∀ z, γ z = g (T.positiveMeridian i z)) ∧ μ.Homotopic γ := by
  obtain ⟨-, hT, -, -, -, hemb, -⟩ := hg
  have hmem : ∀ p : unitInterval × Circle,
      T i (0, ((1 + (p.1 : ℝ) : ℝ) : ℂ) * (p.2 : ℂ)) ∈ L.complement := fun p =>
    T.mem_complement i 0 (mul_ne_zero (Complex.ofReal_ne_zero.2 (by linarith [p.1.2.1]))
      p.2.coe_ne_zero)
  let d : C(unitInterval × Circle, M) :=
    ⟨fun p => g (T i (0, ((1 + (p.1 : ℝ) : ℝ) : ℂ) * (p.2 : ℂ))),
      hemb.continuous.comp (Continuous.subtype_mk ((T.contMDiff i).continuous.comp (by fun_prop))
        hmem)⟩
  let μ : C(Circle, M) := d.comp ((ContinuousMap.const Circle 0).prodMk (ContinuousMap.id _))
  let γ : C(Circle, M) := d.comp ((ContinuousMap.const Circle 1).prodMk (ContinuousMap.id _))
  refine ⟨μ, γ, fun z => by simp [μ, d], fun z => ?_, ⟨⟨d, fun _ => rfl, fun _ => rfl⟩⟩⟩
  simp only [Knot.Tube.positiveMeridian, ContinuousMap.coe_mk, if_pos (hT i)]
  norm_num [γ, d]

end Manifold3

end
