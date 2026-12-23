/-
Two exteriors of one knot are matched with given points on the sutures.
-/
import Canon.Lemmas.Manifold3.SlamDunk.HasMeridian
import Canon.Lemmas.FurtherProofs.InstantonKnot.Closures.ExteriorClass
import Canon.Lemmas.FurtherProofs.InstantonKnot.Closures.Proofs.KnotExteriors
import Canon.Lemmas.FurtherProofs.InstantonKnot.Closures.TurnedAnnuli

/-!
# Matching two exteriors of a knot at given points

Two exteriors of one knot with meridional sutures are homeomorphic as sutured manifolds.  The
homeomorphism may turn the sutures, so that it carries given points of them to given points.  A
full turn of a suture changes the logarithm of a map to the circle that turns once round the
meridians, and so this logarithm can be given as well.

## Main results

* `InstantonKnot.isUnit_degree_of_turnsPositively`: such a map turns once along each suture.
* `InstantonKnot.exists_isSuturedHomeomorph_log`: the homeomorphism.
-/

open Set Function Knot Topology
open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.InstantonKnot

attribute [local instance] Manifold.fact_finrank_euclideanSpace_succ

open Sutured.SuturedManifold

/-- A map of the circle of degree one or minus one has every given logarithm over some arc between
two given points. -/
private theorem exists_angle {f : C(Circle, Circle)} (hf : IsUnit (Circle.degree f))
    {z z' : Circle} {a : ℝ} (h : f z' = f z * Circle.exp a) :
    ∃ α : ℝ, Circle.exp α * z = z' ∧ ∀ ν : unitInterval → ℝ, Continuous ν → ν 0 = 0 →
      (∀ u : unitInterval, f (Circle.exp (u * α) * z) = f z * Circle.exp (ν u)) → ν 1 = a := by
  obtain ⟨F, hF⟩ := Circle.exists_lift f
  obtain ⟨s, rfl⟩ := Circle.exp_surjective z
  obtain ⟨s', rfl⟩ := Circle.exp_surjective z'
  rw [← hF, ← hF, ← Circle.exp_add] at h
  obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 h
  set n : ℤ := -(m * Circle.degree f)
  have hn : (n * Circle.degree f : ℝ) = -m := by
    have h0 : n * Circle.degree f = -m := by
      rw [neg_mul, mul_assoc, Int.isUnit_mul_self hf, mul_one]
    exact_mod_cast h0
  refine ⟨s' + n * (2 * Real.pi) - s, ?_, fun ν hν h0 hu => ?_⟩
  · rw [← Circle.exp_add, sub_add_cancel]
    exact Circle.exp_eq_exp.2 ⟨n, rfl⟩
  · have h1 := Circle.eq_of_exp_eq hν
      (G := fun u : unitInterval => F (u * (s' + n * (2 * Real.pi) - s) + s) - F s) (by fun_prop)
      (fun u => mul_left_cancel (a := f (Circle.exp s)) ?_) 0 (by simp [h0])
    · rw [h1]
      simp only [Icc.coe_one, one_mul, sub_add_cancel]
      rw [Circle.lift_add_int_mul F.continuous hF, hn, hm]
      ring
    · rw [← hu, ← Circle.exp_add, ← hF, ← hF, ← Circle.exp_add]
      congr 1
      ring

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M] {o : Manifold.Orientation (𝓡∂ 3) M}
  {Z : Type} [TopologicalSpace Z] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Z]
  [IsManifold (𝓡 3) ∞ Z] [T2Space Z] {oZ : Manifold.Orientation (𝓡 3) Z} {K : Link (𝓡 3) Z 1}
  {j : M → Z} {T : Tube K} {g : M → ℂ}

/-- A map that turns once round the meridians turns once, in one direction, along each suture. -/
theorem isUnit_degree_of_turnsPositively {γ : Sutured.SuturedManifold o}
    (h : γ.IsKnotExterior K j oZ) (hT : T.PreservesOrientation oZ) (hr : range j = T.exterior)
    (hg : Continuous g) (hn : ∀ x, ‖g x‖ = 1) (hgT : TurnsPositively T j g)
    {i : Fin γ.numAnnuli} {f : C(Circle, Circle)} (hf : ∀ z, (f z : ℂ) = g (γ.collar i (z, 0))) :
    IsUnit (Circle.degree f) := by
  obtain ⟨T₁, hj, -, -, hr₁, -, -, hs⟩ := h
  obtain ⟨t₀, ht⟩ := hs i
  obtain ⟨b, hT₂⟩ := T₁.exists_conjOn_preserves oZ
  let T₂ := T₁.conjOn b
  obtain ⟨F, hF⟩ := exists_extension_complement hj hr hg hn
  let m (T' : Tube K) (t : ℝ) : C(Circle, K.complement) :=
    ⟨fun z => ⟨T' 0 (t, z), T'.mem_complement 0 _ z.coe_ne_zero⟩,
      ((T'.continuous 0).comp (by fun_prop)).subtype_mk _⟩
  have h3 : Circle.degree (F.comp (m T₂ t₀)) = 1 := by
    rw [← degree_eq_one_of_turnsPositively (c := m T 0) hr hF hgT fun _ => rfl,
      degree_meridian_eq hT hT₂ (c := m T 0) (c' := m T₂ 0) (fun _ => rfl) (fun _ => rfl) F]
    have h4 : Continuous fun p : unitInterval × Circle => F (m T₂ ((1 - p.1) * t₀) p.2) :=
      F.continuous.comp (((T₂.continuous 0).comp (by fun_prop)).subtype_mk _)
    exact Circle.degree_eq_of_homotopic ⟨⟨⟨_, h4⟩, fun z => by simp, fun z => by simp⟩⟩
  have hK (x : M) : j x ∈ K.complement :=
    T.exterior_subset_coe_complement (hr ▸ mem_range_self x)
  let a : Circle → K.complement := fun z => ⟨j (γ.suture i z), hK _⟩
  have ha : IsEmbedding a := (Continuous.isClosedEmbedding ((hj.continuous.comp
    ((γ.collar i).contMDiff.continuous.comp (by fun_prop))).subtype_mk _) fun z w h =>
      (Prod.ext_iff.1 ((γ.collar_isEmbedding i).injective
        (hj.injective (congrArg Subtype.val h)))).1).isEmbedding
  have hm : IsEmbedding (m T₂ t₀) := (Continuous.isClosedEmbedding (m T₂ t₀).continuous
    fun z w h => Circle.ext (T₂.apply_eq_iff.1 (congrArg Subtype.val h)).2.1).isEmbedding
  obtain ⟨σ, hσ, hσT⟩ : ∃ σ : Circle → Circle, Surjective σ ∧
      ∀ z : Circle, T₂ 0 (t₀, z) = T₁ 0 (t₀, σ z) := by
    have h (w : ℝ × ℂ) : T₂ 0 w = T₁ 0 (Tube.discConjIf (b 0) w) := T₁.conjOn_apply b 0 w
    cases hb : b 0
    · exact ⟨id, surjective_id, fun z => (h _).trans (by rw [hb]; rfl)⟩
    · exact ⟨_, inv_surjective, fun z => (h _).trans
        (by rw [hb, Circle.coe_inv_eq_conj]; rfl)⟩
  have hr2 : range a = range (m T₂ t₀) := by
    refine Subtype.val_injective.image_injective ?_
    rw [← range_comp, ← range_comp]
    refine (range_comp j (γ.suture i)).trans (ht.trans (Subset.antisymm ?_ ?_))
    · rintro _ ⟨⟨t, w⟩, ⟨rfl, hw⟩, rfl⟩
      obtain ⟨z, hz⟩ := hσ ⟨w, hw⟩
      exact ⟨z, (hσT z).trans (by rw [hz])⟩
    · rintro _ ⟨z, rfl⟩
      exact ⟨(t₀, σ z), ⟨rfl, mem_sphere_zero_iff_norm.2 (σ z).norm_coe⟩, (hσT z).symm⟩
  let ρ : Circle ≃ₜ Circle := ha.toHomeomorph.trans
    ((Homeomorph.setCongr hr2).trans hm.toHomeomorph.symm)
  have hρ (z : Circle) : m T₂ t₀ (ρ z) = a z :=
    congrArg Subtype.val (hm.toHomeomorph.apply_symm_apply _)
  have hfρ : f = (F.comp (m T₂ t₀)).comp (ρ : C(Circle, Circle)) := ContinuousMap.ext fun z =>
    Circle.ext ((hf z).trans ((hF (a z) _ rfl).symm.trans (by rw [← hρ]; rfl)))
  rw [hfρ, Circle.degree_comp, h3, one_mul]
  rcases Circle.degree_homeomorph ρ with h5 | h5 <;> simp [h5]

/-- **Two exteriors of one knot are matched with given points on the sutures**, and with the
logarithm of the quotient of two maps of one class that turn once, positively, round the
meridians. -/
theorem exists_isSuturedHomeomorph_log {M' : Type*} [TopologicalSpace M']
    [ChartedSpace (EuclideanHalfSpace 3) M'] [IsManifold (𝓡∂ 3) ∞ M'] [CompactSpace M'] [T2Space M']
    {o' : Manifold.Orientation (𝓡∂ 3) M'} {j' : M' → Z} {T' : Tube K} {g' : M' → ℂ}
    {γ : Sutured.SuturedManifold o} {γ' : Sutured.SuturedManifold o'} {μ : M ≃ₜ M'}
    {e : Fin γ.numAnnuli ≃ Fin γ'.numAnnuli} (hμ : IsSuturedDiffeo γ γ' μ e)
    (hgμ : SameClassOn univ g (g' ∘ μ)) (h' : γ'.IsKnotExterior K j' oZ)
    (hT' : T'.PreservesOrientation oZ) (hr' : range j' = T'.exterior) (hg' : Continuous g')
    (hn' : ∀ x, ‖g' x‖ = 1) (hgT' : TurnsPositively T' j' g')
    {z : Fin γ.numAnnuli → Circle} (hz : ∀ i, g (γ.collar i (z i, 0)) = 1)
    {z' : Fin γ'.numAnnuli → Circle} (hz' : ∀ i, g' (γ'.collar i (z' i, 0)) = 1) :
    ∃ (μ : M ≃ₜ M') (c : Fin γ.numAnnuli → Circle) (L : C(M, ℝ)),
      (ContMDiff (𝓡∂ 3) (𝓡∂ 3) ∞ μ ∧ o.Preserves o' μ ∧
        IsSuturedHomeomorph γ γ' μ e fun i => .mulLeft (c i)) ∧ (∀ i, c i * z i = z' (e i)) ∧
          (∀ x, g' (μ x) = g x * Complex.exp (L x * Complex.I)) ∧
            ∀ i, L (γ.collar i (z i, 0)) = 0 := by
  obtain ⟨L, hL, hLg⟩ := hgμ
  let k : C(M, Circle) := ⟨fun x => ⟨g' (μ x), mem_sphere_zero_iff_norm.2 (hn' _)⟩,
    (hg'.comp μ.continuous).subtype_mk _⟩
  let f (i : Fin γ.numAnnuli) : C(Circle, Circle) := ⟨fun w => k (γ.collar i (w, 0)),
    k.continuous.comp ((γ.collar i).contMDiff.continuous.comp (by fun_prop))⟩
  have hf (i : Fin γ.numAnnuli) (w : Circle) : (f i w : ℂ) = g' (γ'.collar (e i) (w, 0)) :=
    congrArg g' (hμ.apply_collar i w 0 (by simp))
  have hfz (i : Fin γ.numAnnuli) :
      f i (z' (e i)) = f i (z i) * Circle.exp (-L (γ.collar i (z i, 0))) := by
    have h1 : f i (z i) = Circle.exp (L (γ.collar i (z i, 0))) :=
      Circle.ext ((hLg _ trivial).trans (by rw [hz, one_mul, Circle.coe_exp]))
    rw [h1, ← Circle.exp_add, add_neg_cancel, Circle.exp_zero]
    exact Circle.ext ((hf i _).trans (hz' _))
  choose α hα hαν using fun i => exists_angle
    (isUnit_degree_of_turnsPositively h' hT' hr' hg' hn' hgT' (hf i))
    (hfz i)
  obtain ⟨F, φ, ⟨hφs, hφo, hφ⟩, hF0, hF1, hF⟩ := exists_turn γ α
  let G : C(unitInterval × M, Circle) := ⟨fun q => k (F q) * (k q.2)⁻¹, by fun_prop⟩
  have hG (x : M) : G (0, x) = Circle.exp ((0 : C(M, ℝ)) x) := by simp [G, hF0]
  let ν := Circle.isCoveringMap_exp.liftHomotopy G 0 hG
  have hν (q : unitInterval × M) : k (F q) = k q.2 * Circle.exp (ν q) := by
    have h1 : Circle.exp (ν q) = G q :=
      congrFun (Circle.isCoveringMap_exp.liftHomotopy_lifts G 0 hG) q
    rw [h1, mul_comm]
    exact (inv_mul_cancel_right _ _).symm
  refine ⟨φ.trans μ, fun i => Circle.exp (α i), ⟨fun x => L x + ν (1, x),
    (continuousOn_univ.1 hL).add (ν.continuous.comp (by fun_prop))⟩,
    ⟨hμ.contMDiff.comp hφs, fun x => (hμ.preserves (φ x)).comp (hφo x)
      (hμ.contMDiff.mdifferentiable (by simp) _) (hφs.mdifferentiable (by simp) x),
        hφ.trans hμ.isSuturedHomeomorph⟩, hα, fun x => ?_, fun i => ?_⟩
  · have h1 := congrArg Circle.coeHom (hν (1, x))
    rw [hF1, map_mul] at h1
    refine h1.trans ((congrArg₂ (· * ·) (hLg x trivial) (Circle.coe_exp _)).trans ?_)
    rw [mul_assoc, ← Complex.exp_add, ← add_mul, ← Complex.ofReal_add]
    rfl
  · have h1 := hαν i (fun u => ν (u, γ.collar i (z i, 0))) (ν.continuous.comp (by fun_prop))
      (Circle.isCoveringMap_exp.liftHomotopy_zero G 0 hG _) fun u => ?_
    · exact (congrArg (L _ + ·) h1).trans (add_neg_cancel _)
    · exact (congrArg k (hF u i (z i))).symm.trans (hν (u, _))

end FurtherProofs.InstantonKnot
