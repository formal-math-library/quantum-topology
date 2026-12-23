/-
The first cohomology of the bands of the zero surgery.
-/
import Canon.Lemmas.GordonLitherland.Branched.CupNormalisationCochains
import Canon.Lemmas.Knot.HalfSolvable.BandLevels
import Canon.Lemmas.SingularHomology.LoopChain

/-!
# The first cohomology of the bands

A band of the circle map of the zero surgery is a capped surface times an interval, so a cocycle
of degree one on it which is zero on curves carrying a basis of the first homology of the surface
is a coboundary on it: off the centre of the cap the band moves into the surface, and the open
cap moves to a point of the boundary of the surface.

## Main results

* `AlgebraicTopology.apply_ofPath_eq_zero_of_loopBasis`: cocycles of degree one of a space with a
  basis of curves.
* `Knot.HalfSolvable.IsExteriorBand.exists_isVanishingOn_levelBand`: the first cohomology of a band,
  for any coefficients.
-/

open CategoryTheory Simplicial Opposite Set Metric Topology AlgebraicTopology FundamentalGroup
  SingularSimplex
open scoped unitInterval Manifold

noncomputable section

namespace AlgebraicTopology

variable {X Y F : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace F]
  {R A : Type} [CommRing R] [AddCommGroup A] [Module R A]

/-- A cocycle of degree one has on the chain of a curve its value on the loop of the curve. -/
theorem linearCombination_loopChain (ψ : singularCochain F A 1) (c : C(Circle, F)) :
    Finsupp.linearCombination ℤ ψ (loopChain c) = ψ (ofPath (circleLoop c)) := by
  rw [loopChain, Finsupp.linearCombination_single, one_smul]
  exact congrArg ψ (ext_toMap fun s => (toMap_ofPath (circleLoop c) s).symm)

/-- A cocycle of degree one which is zero on curves carrying a basis of the abelianised fundamental
group is zero on every loop. -/
theorem apply_ofPath_eq_zero_of_loopBasis [PathConnectedSpace F] {x₀ : F} {r : ℕ}
    {c : Fin r → C(Circle, F)}
    (bas : Module.Basis (Fin r) ℤ (Additive (Abelianization (FundamentalGroup F x₀))))
    (hc : ∀ i, ∃ g, RepresentsLoop g (c i) ∧ bas i = Additive.ofMul (Abelianization.of g))
    {ψ : singularCochain F A 1} (hψ : ψ ∈ SingularCochain.oneCocycles F A)
    (h0 : ∀ i, Finsupp.linearCombination ℤ ψ (loopChain (c i)) = 0) {x : F} (γ : Path x x) :
    ψ (ofPath γ) = 0 := by
  let L := SingularCochain.loopHom x₀ ⟨ψ, hψ⟩
  let l : Additive (Abelianization (FundamentalGroup F x₀)) →+ A :=
    MonoidHom.toAdditiveLeft (Abelianization.lift (AddMonoidHom.toMultiplicativeRight L))
  have hl : l.toIntLinearMap = 0 := bas.ext fun i => by
    obtain ⟨g, ⟨q, hq⟩, hg⟩ := hc i
    obtain ⟨η, hη⟩ := Path.Homotopic.Quotient.mk_surjective (toPath g)
    obtain rfl : g = fromPath (Path.Homotopic.Quotient.mk η) := by rw [hη]
    rw [fundamentalGroupMulEquivOfPath_mk] at hq
    have h1 := SingularCochain.map_ofPath_eq_of_homotopic hψ (Path.Homotopic.Quotient.exact hq)
    rw [SingularCochain.map_ofPath_trans hψ, SingularCochain.map_ofPath_trans hψ,
      SingularCochain.map_ofPath_symm hψ, ← linearCombination_loopChain ψ, h0] at h1
    rw [hg]
    change ψ (ofPath η) = 0
    rw [← h1]
    abel
  have hL : L = 0 := AddMonoidHom.ext fun g =>
    LinearMap.congr_fun hl (Additive.ofMul (Abelianization.of g.toMul))
  exact DFunLike.congr_fun (SingularCochain.loopHom_eq_zero_of_mem_oneCoboundaries x ⟨ψ, hψ⟩
    (SingularCochain.mem_oneCoboundaries_of_loopHom_eq_zero x₀ ⟨ψ, hψ⟩ hL))
    (Additive.ofMul (fromPath (Path.Homotopic.Quotient.mk γ)))

/-- A cocycle of degree one on `W` is a coboundary on the image of a map which can be moved within
`W` into the image of a space on whose loops the cocycle is zero. -/
theorem exists_isVanishingOn_range_of_deformation {W : Set X} {ψ : singularCochain X A 1}
    (hψ : IsVanishingOn (singularCoboundary R X A 1 ψ) W) {g : C(F, X)} (hg : IsEmbedding g)
    (hzero : ∀ (x : F) (γ : Path x x), ψ (ofPath (γ.map g.continuous)) = 0)
    {f : C(Y, X)} (hf : IsEmbedding f) (H : C(I × Y, X)) (hHW : ∀ q, H q ∈ W)
    (h0 : ∀ y, H (0, y) = f y) (h1 : ∀ y, H (1, y) ∈ range g) :
    ∃ χ, IsVanishingOn (ψ - singularCoboundary R X A 0 χ) (range f) := by
  refine exists_isVanishingOn_sub_coboundary_of_loops
    (hψ.mono (range_subset_iff.2 fun y => h0 y ▸ hHW _)) fun x γ hγ => ?_
  let δ : C(I, Y) := ⟨fun s => hf.toHomeomorph.symm ⟨γ s, hγ s⟩,
    hf.toHomeomorph.symm.continuous.comp (γ.continuous.subtype_mk hγ)⟩
  have hδ : ∀ s, f (δ s) = γ s := fun s =>
    congrArg Subtype.val (hf.toHomeomorph.apply_symm_apply ⟨γ s, hγ s⟩)
  have hδ01 : δ 0 = δ 1 := hf.injective (by rw [hδ, hδ, γ.source, γ.target])
  let ε : C(I, F) := ⟨fun s => hg.toHomeomorph.symm ⟨H (1, δ s), h1 _⟩,
    hg.toHomeomorph.symm.continuous.comp (Continuous.subtype_mk (by fun_prop) _)⟩
  have hε : ∀ s, g (ε s) = H (1, δ s) := fun s =>
    congrArg Subtype.val (hg.toHomeomorph.apply_symm_apply ⟨H (1, δ s), h1 _⟩)
  have hε01 : ε 0 = ε 1 := hg.injective (by rw [hε, hε, hδ01])
  let η : Path (ε 0) (ε 0) := ⟨ε, rfl, hε01.symm⟩
  rw [apply_ofPath_eq_of_freeHomotopy_of_isVanishingOn hψ
    (H.comp ⟨fun q : I × I => (q.1, δ q.2), by fun_prop⟩) (fun _ => hHW _)
    (fun r => congrArg (fun y => H (r, y)) hδ01) γ (η.map g.continuous)
    (fun s => ((h0 _).trans (hδ s)).symm) fun s => hε s]
  exact hzero _ η

/-- A cocycle on the union of two open sets which is a coboundary on each of them, of cochains that
agree on the intersection, is a coboundary. -/
theorem exists_isVanishingOn_union_of_sub {U V : Set X} (hU : IsOpen U) (hV : IsOpen V) {m : ℕ}
    {ψ : singularCochain X A (m + 1)}
    (hψ : IsVanishingOn (singularCoboundary R X A (m + 1) ψ) (U ∪ V)) {α β : singularCochain X A m}
    (hα : IsVanishingOn (ψ - singularCoboundary R X A m α) U)
    (hβ : IsVanishingOn (ψ - singularCoboundary R X A m β) V) (h : IsVanishingOn (α - β) (U ∩ V)) :
    ∃ χ, IsVanishingOn (ψ - singularCoboundary R X A m χ) (U ∪ V) := by
  obtain ⟨ε, hεU, hεV⟩ := exists_isVanishingOn_sub_of_inter h
  have hΞU : IsVanishingOn (ψ - singularCoboundary R X A m ε) U := by
    have h1 := hα.sub (hεU.singularCoboundary R)
    rwa [map_sub, sub_sub_sub_cancel_right] at h1
  have hΞV : IsVanishingOn (ψ - singularCoboundary R X A m ε) V := by
    have h1 := hβ.sub (hεV.singularCoboundary R)
    rwa [map_sub, sub_sub_sub_cancel_right] at h1
  obtain ⟨ζ, -, -, hζ⟩ := exists_isVanishingOn_sub_coboundary_union (R := R) hU hV _ hΞU hΞV
    (by rwa [map_sub, singularCoboundary_singularCoboundary, sub_zero])
  exact ⟨ε + ζ, by rwa [map_add, ← sub_sub]⟩

/-- Where a cochain of degree zero has zero coboundary it is equal at the ends of a path. -/
theorem vertexAt_eq_of_path {T : Set X} {φ : singularCochain X A 0}
    (hφ : IsVanishingOn (singularCoboundary R X A 0 φ) T) {x y : X} (γ : Path x y)
    (hγ : ∀ t, γ t ∈ T) :
    φ (SingularSimplex.vertexAt x) = φ (SingularSimplex.vertexAt y) := by
  have h := hφ (SingularSimplex.ofPath γ) fun t => by
    rw [SingularSimplex.toMap_ofPath]
    exact hγ _
  rw [singularCoboundary_zero_apply, sub_eq_zero] at h
  rw [SingularSimplex.δ_zero_ofPath, SingularSimplex.δ_one_ofPath] at h
  exact h.symm

end AlgebraicTopology

/-- A continuous map given on the members of a closed cover by two embedded spaces. -/
theorem Topology.IsClosedEmbedding.exists_glue {A B U Z : Type*} [TopologicalSpace A]
    [TopologicalSpace B] [TopologicalSpace U] [TopologicalSpace Z] {f : A → U} {g : B → U}
    (hf : IsClosedEmbedding f) (hg : IsClosedEmbedding g) (hcov : ∀ u, u ∈ range f ∨ u ∈ range g)
    (k : C(A, Z)) (l : C(B, Z)) (hkl : ∀ a b, f a = g b → k a = l b) :
    ∃ h : C(U, Z), (∀ a, h (f a) = k a) ∧ ∀ b, h (g b) = l b := by
  let φ : C(A ⊕ B, U) := ⟨Sum.elim f g, hf.continuous.sumElim hg.continuous⟩
  have hq : IsQuotientMap φ := (hf.isClosedMap.sumElim hg.isClosedMap).isQuotientMap φ.continuous
    fun u => by rcases hcov u with ⟨a, rfl⟩ | ⟨b, rfl⟩; exacts [⟨.inl a, rfl⟩, ⟨.inr b, rfl⟩]
  let v : C(A ⊕ B, Z) := ⟨Sum.elim k l, k.continuous.sumElim l.continuous⟩
  have hv : Function.FactorsThrough v φ := by
    rintro (a | b) (a' | b') h <;> simp only [φ, v, ContinuousMap.coe_mk, Sum.elim_inl,
      Sum.elim_inr] at h ⊢
    · rw [hf.injective h]
    · exact hkl a b' h
    · exact (hkl a' b h.symm).symm
    · rw [hg.injective h]
  exact ⟨hq.lift v hv, fun a => DFunLike.congr_fun (hq.lift_comp v hv) (.inl a),
    fun b => DFunLike.congr_fun (hq.lift_comp v hv) (.inr b)⟩

namespace Knot.HalfSolvable

/-- The point of the circle at the height `t`. -/
def heightPoint : C(ℝ, Circle) :=
  ⟨fun t => Circle.exp (Real.arctan t), Circle.exp.continuous.comp (by fun_prop)⟩

/-- The heights are embedded in the circle. -/
theorem heightPoint_injective : Function.Injective heightPoint := fun s t h => by
  refine Real.arctan_injective ((Circle.exp_injOn_Icc (a := -(Real.pi / 2)) (b := Real.pi / 2)
    (by linarith [Real.pi_pos])) ⟨(Real.arctan_mem_Ioo s).1.le, (Real.arctan_mem_Ioo s).2.le⟩
    ⟨(Real.arctan_mem_Ioo t).1.le, (Real.arctan_mem_Ioo t).2.le⟩ h)

/-- The heights are an open embedding. -/
theorem isOpenEmbedding_heightPoint : IsOpenEmbedding heightPoint := by
  have hatan : IsOpenEmbedding Real.arctan := by
    refine ⟨Real.arctan_strictMono.isEmbedding_of_ordConnected (by
      rw [Real.range_arctan]; exact ordConnected_Ioo), ?_⟩
    rw [Real.range_arctan]
    exact isOpen_Ioo
  exact (Circle.isCoveringMap_exp.isLocalHomeomorph.comp
    hatan.isLocalHomeomorph).isOpenEmbedding_of_injective heightPoint_injective

/-- The heights of a band. -/
def bandHeights (a b : ℝ) : Set ℝ := {t | 2 * Real.arctan t ∈ Ioo a b}

/-- The heights of a band form an interval. -/
theorem convex_bandHeights (a b : ℝ) : Convex ℝ (bandHeights a b) := by
  refine OrdConnected.convex ⟨fun u hu v hv t ht => ?_⟩
  have h1 := Real.arctan_strictMono.monotone ht.1
  have h2 := Real.arctan_strictMono.monotone ht.2
  exact ⟨by linarith [hu.1], by linarith [hv.2]⟩

/-- A segment of heights stays in the band. -/
theorem mix_mem_bandHeights {a b s t : ℝ} (u : I) (ht : t ∈ bandHeights a b)
    (hs : s ∈ bandHeights a b) : (1 - (u : ℝ)) * t + (u : ℝ) * s ∈ bandHeights a b :=
  convex_bandHeights a b ht hs (by linarith [u.2.2]) u.2.1 (by ring)

/-- The core of the new solid torus. -/
def capCentre {L : Link (𝓡 3) CappedTube.Sphere₃ 1} (T : Tube L) :
    C(Circle, T.ZeroSurgerySpace) :=
  T.newTorus.comp ((ContinuousMap.const _ ⟨0, by simp⟩).prodMk (ContinuousMap.id _))

/-- The core is off the exterior. -/
theorem capCentre_notMem_range {L : Link (𝓡 3) CappedTube.Sphere₃ 1} (T : Tube L) (y : Circle) :
    capCentre T y ∉ range T.toSurgery := by
  rintro ⟨e, he⟩
  obtain ⟨τ, -, hτ⟩ := T.toSurgery_eq_newTorus_iff.1 he
  exact Complex.exp_ne_zero _ hτ.symm

/-- A point of the new solid torus off the core has non-zero disc coordinate. -/
theorem ne_zero_of_notMem_capCentre {L : Link (𝓡 3) CappedTube.Sphere₃ 1} {T : Tube L}
    {w : closedBall (0 : ℂ) 1} {v : Circle} (h : T.newTorus (w, v) ∉ range (capCentre T)) :
    (w : ℂ) ≠ 0 := fun hw =>
  h ⟨v, congrArg (fun z => T.newTorus (z, v)) (Subtype.ext hw.symm)⟩

namespace IsExteriorBand

variable {k : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1} {F : Set (EuclideanSpace ℝ (Fin 3))}
    {T : Tube k.toSphere} {β : C(F × ℝ, T.exterior)}
  (h : IsExteriorBand T β) {p : C(T.ZeroSurgerySpace, Circle)}
  (hpβ : ∀ q, p (T.toSurgery (β q)) = levelValue q.2)
  (hpo : ∀ x ∉ range β, p (T.toSurgery x) = Circle.exp Real.pi)
  (hpn : ∀ q, p (T.newTorus q) = sideSquare q.2)
  {a b : ℝ} (ha : -Real.pi ≤ a) (hb : b ≤ Real.pi)

include h in
/-- The seam: over the knot the band is the rim of the cap. -/
theorem toSurgery_eq_newTorus (τ t : ℝ) (w : closedBall (0 : ℂ) 1)
    (hw : (w : ℂ) = Complex.exp (τ * Complex.I)) :
    T.toSurgery (β (⟨k 0 τ, h.knot_mem τ⟩, t)) = T.newTorus (w, heightPoint t) := by
  refine (T.toSurgery_eq_newTorus_iff).2 ⟨τ, ?_, hw⟩
  rw [h.rim _ τ t rfl]
  simp [heightPoint, Circle.coe_exp]

include hpβ hpo ha hb in
/-- The copies of the surface at the heights of a band lie in it. -/
theorem toSurgery_mem_band (q : F) {t : ℝ} (ht : t ∈ bandHeights a b) :
    T.toSurgery (β (q, t)) ∈ levelBand p a b :=
  (toSurgery_mem_levelBand_iff hpβ hpo ha hb _).2 ⟨(q, t), rfl, ht⟩

include hpn ha hb in
/-- The discs of the new solid torus at the heights of a band lie in it. -/
theorem newTorus_mem_band (w : closedBall (0 : ℂ) 1) {t : ℝ} (ht : t ∈ bandHeights a b) :
    T.newTorus (w, heightPoint t) ∈ levelBand p a b :=
  (newTorus_mem_levelBand_iff hpn ha hb _).2 ⟨Real.arctan t, rfl, ht⟩

include hpn ha hb in
/-- The points of a band in the new solid torus have heights. -/
theorem exists_height {w : closedBall (0 : ℂ) 1} {v : Circle}
    (hv : T.newTorus (w, v) ∈ levelBand p a b) : ∃ t ∈ bandHeights a b, heightPoint t = v := by
  obtain ⟨θ, hθv, hθ⟩ := (newTorus_mem_levelBand_iff hpn ha hb _).1 hv
  refine ⟨Real.tan θ, ?_, ?_⟩
  · show 2 * Real.arctan (Real.tan θ) ∈ Ioo a b
    rwa [Real.arctan_tan (by linarith [hθ.1]) (by linarith [hθ.2])]
  · show Circle.exp (Real.arctan (Real.tan θ)) = v
    rw [Real.arctan_tan (by linarith [hθ.1]) (by linarith [hθ.2]), hθv]

/-- The radial push to the rim stays in the disc. -/
theorem radial_mem_closedBall (u : I) {w : ℂ} (hw : w ≠ 0) (hw1 : ‖w‖ ≤ 1) :
    ((1 - (u : ℝ)) + (u : ℝ) / ‖w‖) • w ∈ closedBall (0 : ℂ) 1 := by
  have h1 := norm_pos_iff.2 hw
  rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg
    (add_nonneg (by linarith [u.2.2]) (div_nonneg u.2.1 h1.le)), add_mul,
    div_mul_cancel₀ _ h1.ne']
  nlinarith [u.2.2]

include h hpβ hpo hpn ha hb in
/-- Off the core a band moves, within itself, to the copy of the surface at a height in it. -/
theorem exists_pushOffCore {s : ℝ} (hs : s ∈ bandHeights a b) :
    ∃ H : C(I × ↥(levelBand p a b \ range (capCentre T)), T.ZeroSurgerySpace),
      (∀ z, H z ∈ levelBand p a b) ∧ (∀ y, H (0, y) = y) ∧
      ∀ y, ∃ q : F, T.toSurgery (β (q, s)) = H (1, y) := by
  let J := bandHeights a b
  let U := levelBand p a b \ range (capCentre T)
  let D : Set (closedBall (0 : ℂ) 1) := {w | (w : ℂ) ≠ 0}
  let fA : F × J → U := fun q => ⟨T.toSurgery (β (q.1, q.2)),
    toSurgery_mem_band hpβ hpo ha hb q.1 q.2.2,
    fun ⟨v, hv⟩ => capCentre_notMem_range T v ⟨_, hv.symm⟩⟩
  let fB : D × J → U := fun q => ⟨T.newTorus (q.1.1, heightPoint q.2),
    newTorus_mem_band hpn ha hb _ q.2.2, fun ⟨v, hv⟩ => q.1.2
      (congrArg (fun z : closedBall (0 : ℂ) 1 × Circle => (z.1 : ℂ))
        (T.isClosedEmbedding_newTorus.injective hv.symm))⟩
  have hfA : IsClosedEmbedding fA := by
    refine ⟨IsEmbedding.of_comp (Continuous.subtype_mk (by fun_prop) _) continuous_subtype_val
      ((T.isClosedEmbedding_toSurgery.isEmbedding.comp h.isOpenEmbedding.isEmbedding).comp
        (IsEmbedding.id.prodMap IsEmbedding.subtypeVal)), ?_⟩
    have : range fA = Subtype.val ⁻¹' range T.toSurgery := by
      ext y
      constructor
      · rintro ⟨q, rfl⟩
        exact ⟨_, rfl⟩
      · rintro ⟨e, he⟩
        obtain ⟨⟨q, t⟩, rfl, ht⟩ :=
          (toSurgery_mem_levelBand_iff hpβ hpo ha hb e).1 (he ▸ y.2.1)
        exact ⟨(q, ⟨t, ht⟩), Subtype.ext he⟩
    rw [this]
    exact T.isClosedEmbedding_toSurgery.isClosed_range.preimage continuous_subtype_val
  have hfB : IsClosedEmbedding fB := by
    refine ⟨IsEmbedding.of_comp (Continuous.subtype_mk (by fun_prop) _) continuous_subtype_val
      (T.isClosedEmbedding_newTorus.isEmbedding.comp
        (IsEmbedding.subtypeVal.prodMap
          (isOpenEmbedding_heightPoint.isEmbedding.comp IsEmbedding.subtypeVal))), ?_⟩
    have : range fB = Subtype.val ⁻¹' range T.newTorus := by
      ext y
      constructor
      · rintro ⟨q, rfl⟩
        exact ⟨_, rfl⟩
      · rintro ⟨⟨w, v⟩, he⟩
        obtain ⟨t, ht, rfl⟩ := exists_height hpn ha hb (he ▸ y.2.1)
        exact ⟨(⟨w, ne_zero_of_notMem_capCentre (he ▸ y.2.2)⟩, ⟨t, ht⟩), Subtype.ext he⟩
    rw [this]
    exact T.isClosedEmbedding_newTorus.isClosed_range.preimage continuous_subtype_val
  have hcov : ∀ y : U, y ∈ range fA ∨ y ∈ range fB := fun ⟨y, hy⟩ => by
    rcases T.surgery_cases y with ⟨e, rfl⟩ | ⟨⟨w, v⟩, rfl⟩
    · obtain ⟨⟨q, t⟩, rfl, ht⟩ := (toSurgery_mem_levelBand_iff hpβ hpo ha hb e).1 hy.1
      exact Or.inl ⟨(q, ⟨t, ht⟩), rfl⟩
    · obtain ⟨t, ht, rfl⟩ := exists_height hpn ha hb hy.1
      exact Or.inr ⟨(⟨w, ne_zero_of_notMem_capCentre hy.2⟩, ⟨t, ht⟩), rfl⟩
  let kA : C(I × (F × J), T.ZeroSurgerySpace) :=
    (T.toSurgery.comp β).comp
      ⟨fun z => (z.2.1, (1 - (z.1 : ℝ)) * (z.2.2 : ℝ) + (z.1 : ℝ) * s), by fun_prop⟩
  let kB : C(I × (D × J), T.ZeroSurgerySpace) :=
    T.newTorus.comp
      ⟨fun z => (⟨((1 - (z.1 : ℝ)) + (z.1 : ℝ) / ‖(z.2.1.1 : ℂ)‖) • (z.2.1.1 : ℂ),
          radial_mem_closedBall z.1 z.2.1.2 (mem_closedBall_zero_iff.1 z.2.1.1.2)⟩,
        heightPoint ((1 - (z.1 : ℝ)) * (z.2.2 : ℝ) + (z.1 : ℝ) * s)),
      by
        have hdiv : Continuous fun z : I × (D × J) => (z.1 : ℝ) / ‖(z.2.1.1 : ℂ)‖ :=
          Continuous.div (by fun_prop) (by fun_prop) fun z => norm_ne_zero_iff.2 z.2.1.2
        exact (Continuous.subtype_mk (((by fun_prop : Continuous
          fun z : I × (D × J) => (1 - (z.1 : ℝ))).add hdiv).smul (by fun_prop)) _).prodMk
          (by fun_prop)⟩
  obtain ⟨H, hHA, hHB⟩ := (IsClosedEmbedding.id (X := I).prodMap hfA).exists_glue
    (IsClosedEmbedding.id (X := I).prodMap hfB) (fun ⟨u, y⟩ => by
      rcases hcov y with ⟨q, rfl⟩ | ⟨q, rfl⟩
      · exact Or.inl ⟨(u, q), rfl⟩
      · exact Or.inr ⟨(u, q), rfl⟩)
    kA kB (by
      rintro ⟨u, q, t, ht⟩ ⟨u', ⟨w, hw0⟩, t', ht'⟩ he
      obtain rfl : u = u' := congrArg Prod.fst he
      replace he : fA (q, ⟨t, ht⟩) = fB (⟨w, hw0⟩, ⟨t', ht'⟩) := congrArg Prod.snd he
      replace he : T.toSurgery (β (q, t)) = T.newTorus (w, heightPoint t') :=
        congrArg Subtype.val he
      obtain ⟨τ, hτ, hw⟩ := T.toSurgery_eq_newTorus_iff.1 he
      have hfr : β (q, t) = T.framingTorus (Circle.exp τ, heightPoint t') :=
        Subtype.ext (hτ.trans (T.framingTorus_exp τ _).symm)
      obtain ⟨τ', hτ', hq, ht''⟩ := h.exists_of_eq_framingTorus hfr
      obtain rfl : t' = t := heightPoint_injective ht''
      obtain rfl : q = ⟨k 0 τ', h.knot_mem τ'⟩ := Subtype.ext hq
      show T.toSurgery (β (_, (1 - (u : ℝ)) * t' + (u : ℝ) * s)) = T.newTorus (_, _)
      refine h.toSurgery_eq_newTorus τ' _ _ ?_
      show ((1 - (u : ℝ)) + (u : ℝ) / ‖(w : ℂ)‖) • (w : ℂ) = _
      rw [hw, Complex.norm_exp_ofReal_mul_I, div_one, sub_add_cancel, one_smul, ← Circle.coe_exp,
        ← Circle.coe_exp, hτ'])
  refine ⟨H, fun ⟨u, y⟩ => ?_, fun y => ?_, fun y => ?_⟩
  · rcases hcov y with ⟨q, rfl⟩ | ⟨q, rfl⟩
    · rw [show H (u, fA q) = _ from hHA (u, q)]
      exact toSurgery_mem_band hpβ hpo ha hb _ (mix_mem_bandHeights u q.2.2 hs)
    · rw [show H (u, fB q) = _ from hHB (u, q)]
      exact newTorus_mem_band hpn ha hb _ (mix_mem_bandHeights u q.2.2 hs)
  · rcases hcov y with ⟨q, rfl⟩ | ⟨q, rfl⟩
    · rw [show H (0, fA q) = _ from hHA (0, q)]
      simp [kA, fA]
    · rw [show H (0, fB q) = _ from hHB (0, q)]
      simp [kB, fB]
  · rcases hcov y with ⟨q, rfl⟩ | ⟨q, rfl⟩
    · rw [show H (1, fA q) = _ from hHA (1, q)]
      exact ⟨q.1, by simp [kA]⟩
    · rw [show H (1, fB q) = _ from hHB (1, q)]
      refine ⟨⟨k 0 (Complex.arg (q.1.1 : ℂ)), h.knot_mem _⟩, ?_⟩
      show T.toSurgery (β (_, s)) = T.newTorus (_, heightPoint _)
      simp only [Set.Icc.coe_one, sub_self, zero_mul, one_mul, zero_add]
      refine h.toSurgery_eq_newTorus _ _ _ ?_
      show (1 / ‖(q.1.1 : ℂ)‖) • (q.1.1 : ℂ) = _
      have hne : (‖(q.1.1 : ℂ)‖ : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 q.1.2)
      rw [Complex.real_smul, one_div, Complex.ofReal_inv, inv_mul_eq_iff_eq_mul₀ hne]
      exact (Complex.norm_mul_exp_arg_mul_I _).symm

/-- The open discs of the new solid torus. -/
def openDisc : Set (closedBall (0 : ℂ) 1) := {w | ‖(w : ℂ)‖ < 1}

variable (T a b) in
/-- The open cap of a band. -/
def openCap : C(openDisc × bandHeights a b, T.ZeroSurgerySpace) :=
  T.newTorus.comp ⟨fun q => (q.1.1, heightPoint q.2), by fun_prop⟩

theorem isEmbedding_openCap : IsEmbedding (openCap T a b) :=
  T.isClosedEmbedding_newTorus.isEmbedding.comp (IsEmbedding.subtypeVal.prodMap
    (isOpenEmbedding_heightPoint.isEmbedding.comp IsEmbedding.subtypeVal))

include h hpn ha hb in
/-- A band off the exterior is its open cap. -/
theorem range_openCap : range (openCap T a b) = levelBand p a b \ range T.toSurgery := by
  refine subset_antisymm ?_ fun y hy => ?_
  · rintro _ ⟨⟨w, t⟩, rfl⟩
    refine ⟨newTorus_mem_band hpn ha hb _ t.2, ?_⟩
    rintro ⟨e, he⟩
    obtain ⟨τ, -, hw⟩ := T.toSurgery_eq_newTorus_iff.1 he
    have h1 : ‖(w.1 : ℂ)‖ < 1 := w.2
    rw [show (w.1 : ℂ) = Complex.exp (τ * Complex.I) from hw, Complex.norm_exp_ofReal_mul_I] at h1
    exact lt_irrefl _ h1
  · rcases T.surgery_cases y with ⟨e, rfl⟩ | ⟨⟨w, v⟩, rfl⟩
    · exact (hy.2 ⟨e, rfl⟩).elim
    · obtain ⟨t, ht, rfl⟩ := exists_height hpn ha hb hy.1
      refine ⟨(⟨w, ?_⟩, ⟨t, ht⟩), rfl⟩
      refine lt_of_le_of_ne (mem_closedBall_zero_iff.1 w.2) fun hw => hy.2 ?_
      obtain ⟨τ, hτ⟩ := CappedTube.exists_eq_exp_of_norm_eq_one hw
      exact ⟨_, h.toSurgery_eq_newTorus τ t w hτ⟩

include h hpn ha hb in
/-- The open cap moves, within the band, to a point of a copy of the surface. -/
theorem exists_pushCap {s : ℝ} (hs : s ∈ bandHeights a b) :
    ∃ H : C(I × (openDisc × bandHeights a b), T.ZeroSurgerySpace),
      (∀ z, H z ∈ levelBand p a b) ∧ (∀ y, H (0, y) = openCap T a b y) ∧
      ∀ y, ∃ q : F, T.toSurgery (β (q, s)) = H (1, y) := by
  refine ⟨T.newTorus.comp ⟨fun z => (⟨(1 - (z.1 : ℝ)) • (z.2.1.1 : ℂ) + (z.1 : ℝ) • (1 : ℂ),
        convex_closedBall (0 : ℂ) 1 z.2.1.1.2 (by simp) (by linarith [z.1.2.2]) z.1.2.1 (by ring)⟩,
      heightPoint ((1 - (z.1 : ℝ)) * (z.2.2 : ℝ) + (z.1 : ℝ) * s)), by fun_prop⟩,
    fun z => newTorus_mem_band hpn ha hb _ (mix_mem_bandHeights z.1 z.2.2.2 hs),
    fun y => by simp [openCap], fun y => ⟨⟨k 0 0, h.knot_mem _⟩, ?_⟩⟩
  show T.toSurgery (β (_, s)) = T.newTorus (_, heightPoint _)
  simp only [Set.Icc.coe_one, sub_self, zero_mul, one_mul, zero_add]
  exact h.toSurgery_eq_newTorus _ _ _ (by simp)

include h hpn ha hb in
/-- The cap of a band off the core is path connected. -/
theorem exists_path_punctured {s : ℝ} (hs : s ∈ bandHeights a b) :
    ∃ y₀, ∀ y ∈ (levelBand p a b \ range (capCentre T)) ∩ (levelBand p a b \ range T.toSurgery),
      ∃ γ : Path y y₀, ∀ t, γ t ∈
        (levelBand p a b \ range (capCentre T)) ∩ (levelBand p a b \ range T.toSurgery) := by
  rw [← h.range_openCap hpn ha hb]
  let ψ : C((Ioo (0 : ℝ) 1 × ℝ × bandHeights a b), T.ZeroSurgerySpace) :=
    T.newTorus.comp ⟨fun z => (⟨(z.1 : ℝ) • Complex.exp (z.2.1 * Complex.I), by
      rw [mem_closedBall_zero_iff, norm_smul, Complex.norm_exp_ofReal_mul_I, mul_one,
        Real.norm_of_nonneg z.1.2.1.le]
      exact z.1.2.2.le⟩, heightPoint z.2.2), by fun_prop⟩
  have : PathConnectedSpace (Ioo (0 : ℝ) 1 × ℝ × bandHeights a b) := by
    have : PathConnectedSpace (Ioo (0 : ℝ) 1) := isPathConnected_iff_pathConnectedSpace.1
      ((convex_Ioo 0 1).isPathConnected ⟨1 / 2, by norm_num⟩)
    have : PathConnectedSpace (bandHeights a b) := isPathConnected_iff_pathConnectedSpace.1
      ((convex_bandHeights a b).isPathConnected ⟨s, hs⟩)
    infer_instance
  have hψ : ∀ z : (Ioo (0 : ℝ) 1 × ℝ × bandHeights a b), ψ z ∈
      (levelBand p a b \ range (capCentre T)) ∩ range (openCap T a b) := by
    intro z
    have hn : ‖(z.1 : ℝ) • Complex.exp (z.2.1 * Complex.I)‖ = (z.1 : ℝ) := by
      rw [norm_smul, Complex.norm_exp_ofReal_mul_I, mul_one, Real.norm_of_nonneg z.1.2.1.le]
    refine ⟨⟨newTorus_mem_band hpn ha hb _ z.2.2.2, ?_⟩, ?_⟩
    · rintro ⟨v, hv⟩
      have h1 := congrArg (fun z : closedBall (0 : ℂ) 1 × Circle => ‖(z.1 : ℂ)‖)
        (T.isClosedEmbedding_newTorus.injective hv)
      simp only [ContinuousMap.prod_eval, ContinuousMap.const_apply, ContinuousMap.coe_mk,
        norm_zero] at h1
      exact z.1.2.1.ne (h1.trans hn)
    · exact ⟨(⟨_, show ‖_‖ < 1 from hn.symm ▸ z.1.2.2⟩, z.2.2), rfl⟩
  refine ⟨ψ (⟨1 / 2, by norm_num⟩, 0, ⟨s, hs⟩), fun y hy => ?_⟩
  obtain ⟨hy₁, ⟨w, t⟩, rfl⟩ := hy
  have hw : (w.1 : ℂ) ≠ 0 := ne_zero_of_notMem_capCentre hy₁.2
  let z : (Ioo (0 : ℝ) 1 × ℝ × bandHeights a b) := (⟨‖(w.1 : ℂ)‖, norm_pos_iff.2 hw, w.2⟩,
      Complex.arg (w.1 : ℂ), t)
  have hz : openCap T a b (w, t) = ψ z := by
    refine congrArg (fun z => T.newTorus (z, heightPoint t)) (Subtype.ext ?_)
    show (w.1 : ℂ) = ‖(w.1 : ℂ)‖ • Complex.exp (_ * Complex.I)
    rw [Complex.real_smul, Complex.norm_mul_exp_arg_mul_I]
  refine ⟨((PathConnectedSpace.somePath z _).map ψ.continuous).cast hz rfl, fun t' => hψ _⟩

include h hpβ hpo hpn ha hb in
/-- **The first cohomology of a band.**  A cocycle of degree one on a band of the circle map, for
any coefficients, which is zero on the copies at a height in it of curves carrying a basis of the
homology of the surface is a coboundary on it. -/
theorem exists_isVanishingOn_levelBand [CompactSpace F] [PathConnectedSpace F] {R A : Type}
    [CommRing R] [AddCommGroup A] [Module R A] {s : ℝ} (hs : 2 * Real.arctan s ∈ Ioo a b)
    {x₀ : F} {r : ℕ} (c : Fin r → C(Circle, F))
    (bas : Module.Basis (Fin r) ℤ (Additive (Abelianization (FundamentalGroup F x₀))))
    (hc : ∀ i, ∃ g, RepresentsLoop g (c i) ∧ bas i = Additive.ofMul (Abelianization.of g))
    {x : singularCochain T.ZeroSurgerySpace A 1}
    (hx : IsVanishingOn (singularCoboundary R _ A 1 x) (levelBand p a b))
    (h0 : ∀ i, Finsupp.linearCombination ℤ x
      (loopChain ((T.toSurgery.comp β).comp ((c i).prodMk (ContinuousMap.const _ s)))) = 0) :
    ∃ χ, IsVanishingOn (x - singularCoboundary R _ A 0 χ) (levelBand p a b) := by
  set W := levelBand p a b
  -- the surface at the height of the curves
  set gs : C(F, T.ZeroSurgerySpace) :=
    (T.toSurgery.comp β).comp ((ContinuousMap.id F).prodMk (ContinuousMap.const _ s))
  have hgs : IsEmbedding gs := (T.isClosedEmbedding_toSurgery.isEmbedding.comp
    h.isOpenEmbedding.isEmbedding).comp (isEmbedding_prodMkLeft s)
  have hzero : ∀ (y : F) (γ : Path y y), x (ofPath (γ.map gs.continuous)) = 0 := by
    intro y γ
    rw [← SingularSimplex.toSSet_map_ofPath gs γ, ← singularCochainMap_apply R A 1 gs x]
    refine apply_ofPath_eq_zero_of_loopBasis bas hc ?_ (fun i => ?_) γ
    · refine (SingularCochain.mem_oneCocyclesSubmodule R).1 ((singularCocycles_one_eq R F A).le ?_)
      rw [singularCocyclesB, LinearMap.mem_ker, ← singularCochainMap_singularCoboundary]
      exact funext fun τ => hx _ fun t => toSurgery_mem_band hpβ hpo ha hb _ hs
    · rw [linearCombination_loopChain, ← h0 i, linearCombination_loopChain,
        singularCochainMap_apply, SingularSimplex.toSSet_map_ofPath]
      exact congrArg x (ofPath_eq_ofPath_of_forall _ _ fun _ => rfl)
  set U₁ : Set T.ZeroSurgerySpace := W \ range (capCentre T)
  set U₂ : Set T.ZeroSurgerySpace := W \ range T.toSurgery
  have hWo : IsOpen W := isOpen_levelBand p a b
  have hU₁ : IsOpen U₁ := hWo.sdiff (isCompact_range (capCentre T).continuous).isClosed
  have hU₂ : IsOpen U₂ := hWo.sdiff T.isClosedEmbedding_toSurgery.isClosed_range
  have hU : U₁ ∪ U₂ = W := by
    refine subset_antisymm (union_subset sdiff_subset sdiff_subset) fun y hy => ?_
    by_cases hyc : y ∈ range (capCentre T)
    · obtain ⟨v, rfl⟩ := hyc
      exact Or.inr ⟨hy, capCentre_notMem_range T v⟩
    · exact Or.inl ⟨hy, hyc⟩
  obtain ⟨α₁, hα₁⟩ : ∃ χ, IsVanishingOn (x - singularCoboundary R _ A 0 χ) U₁ := by
    obtain ⟨H, hHW, hH0, hH1⟩ := h.exists_pushOffCore hpβ hpo hpn ha hb hs
    rw [show U₁ = range (⟨Subtype.val, continuous_subtype_val⟩ : C(U₁, T.ZeroSurgerySpace)) from
      Subtype.range_coe.symm]
    exact exists_isVanishingOn_range_of_deformation hx hgs hzero IsEmbedding.subtypeVal H hHW hH0
      hH1
  obtain ⟨α₂, hα₂⟩ : ∃ χ, IsVanishingOn (x - singularCoboundary R _ A 0 χ) U₂ := by
    obtain ⟨H, hHW, hH0, hH1⟩ := h.exists_pushCap hpn ha hb hs
    rw [show U₂ = range (openCap T a b) from (h.range_openCap hpn ha hb).symm]
    exact exists_isVanishingOn_range_of_deformation hx hgs hzero isEmbedding_openCap H hHW hH0 hH1
  have hd : IsVanishingOn (singularCoboundary R T.ZeroSurgerySpace A 0 (α₁ - α₂)) (U₁ ∩ U₂) := by
    have h1 := (hα₂.mono inter_subset_right).sub (hα₁.mono inter_subset_left)
    rwa [sub_sub_sub_cancel_left, ← map_sub] at h1
  obtain ⟨y₀, hy₀⟩ := h.exists_path_punctured hpn ha hb hs
  set d : A := (α₁ - α₂) (SingularSimplex.vertexAt y₀)
  let dc : singularCochain T.ZeroSurgerySpace A 0 := fun _ => d
  have hdc : singularCoboundary R T.ZeroSurgerySpace A 0 dc = 0 := funext fun τ => by
    rw [singularCoboundary_zero_apply]
    exact sub_self d
  rw [← hU] at hx ⊢
  refine exists_isVanishingOn_union_of_sub hU₁ hU₂ hx (α := α₁) (β := α₂ + dc)
    hα₁ (by rwa [map_add, hdc, add_zero]) fun τ hτ => ?_
  obtain ⟨γ, hγ⟩ := hy₀ _ (hτ (stdSimplex.vertex 0))
  have hτz : τ = SingularSimplex.vertexAt (SingularSimplex.toMap τ (stdSimplex.vertex 0)) :=
    SingularSimplex.ext_toMap fun t => by
      rw [SingularSimplex.vertexAt, SingularSimplex.toMap_ofMap, ContinuousMap.const_apply]
      exact congrArg _ (Subsingleton.elim t _)
  rw [hτz, Pi.sub_apply, Pi.add_apply, sub_add_eq_sub_sub, sub_eq_zero]
  exact AlgebraicTopology.vertexAt_eq_of_path hd γ hγ

end IsExteriorBand

end Knot.HalfSolvable
