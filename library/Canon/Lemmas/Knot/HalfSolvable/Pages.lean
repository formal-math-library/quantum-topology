/-
The levels of the zero surgery along a capped Seifert surface, with their cycles and classes.
-/
import Canon.Knot.SphereSeifertMatrix
import Canon.Lemmas.Knot.HalfSolvable.BandClasses
import Canon.Lemmas.Knot.HalfSolvable.BandHomology
import Canon.Lemmas.Knot.HalfSolvable.BandLevels
import Canon.Lemmas.Knot.HalfSolvable.Exterior
import Canon.Lemmas.Knot.HalfSolvable.Slice.Band
import Canon.Lemmas.Knot.SeifertMatrixSurface
import Canon.Lemmas.Knot.Signature.Curves

/-!
# The pages of the zero surgery

A Seifert surface of a knot of `ℝ³` gives a zero-framed tube of the knot in the 3-sphere, a map of
the zero surgery to the circle whose levels near `1` are the surface capped by a disc, cycles of
these levels which form a basis of their first homology, and dual classes of the bands with the
transposed Seifert matrix as linking values.

## Main results

* `Knot.HalfSolvable.exists_pages`.
-/

open AlgebraicTopology Set Filter Metric Topology
open scoped Manifold ContDiff Matrix

noncomputable section

namespace Knot.HalfSolvable

/-- The angle of the height of a level is the level. -/
theorem two_mul_arctan_levelHeight {s : ℝ} (hs : s ∈ Ioo (-1 : ℝ) 1) :
    2 * Real.arctan (levelHeight s) = s := by
  rw [levelHeight, Real.arctan_tan (half_mem_Ioo hs).1 (half_mem_Ioo hs).2]
  ring

/-- **The pages.**  An oriented Seifert surface with a Seifert matrix gives the zero surgery the
data of a metaboliser: a map to the circle, cycles of the levels and their dual classes.  On the new
solid torus the map is the angle of the core times a factor with a logarithm. -/
theorem exists_pages {k : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1}
    {F : Set (EuclideanSpace ℝ (Fin 3))} {ν : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (hF : IsSeifertMatrix.IsOrientedSurface k F ν) {g : ℕ}
    {S₀ : Matrix (Fin (2 * g)) (Fin (2 * g)) ℤ} (hS₀ : IsSeifertMatrix.OnSurface F ν S₀) :
    ∃ (T : Tube k.toSphere) (S : Matrix (Fin (2 * g)) (Fin (2 * g)) ℤ)
      (O : singularChain T.ZeroSurgerySpace 3 → T.ZeroSurgerySpace → Prop)
      (p : C(T.ZeroSurgerySpace, Circle))
      (γ : ℝ → Fin (2 * g) → singularChain T.ZeroSurgerySpace 1) (c : ℚ),
      IsSphereSeifertMatrix k.toSphere S ∧ T.IsZeroFramed ∧ IsOrientation O ∧
      PathConnectedSpace T.ZeroSurgerySpace ∧ (c = 1 ∨ c = -1) ∧
      (∀ s ∈ Ioo (-1 : ℝ) 1, ∀ i, γ s i ∈ singularChainsIn _ (p ⁻¹' {Circle.exp s}) 1 ∧
        singularChainBoundary _ 1 (γ s i) = 0) ∧
      End.IsLevelCylinder p 1 γ ∧
      (∀ (R : Type) [CommRing R] (a b : ℝ), -1 ≤ a → b ≤ 1 → ∀ s ∈ Ioo a b,
        ∀ x : singularCochain T.ZeroSurgerySpace R 1,
          IsVanishingOn (singularCoboundary R _ R 1 x) (levelBand p a b) →
            (∀ i, Finsupp.linearCombination ℤ x (γ s i) = 0) →
              ∃ χ, IsVanishingOn (x - singularCoboundary R _ R 0 χ) (levelBand p a b)) ∧
      End.IsLevelDual γ O p 1 (Sᵀ.map (Int.castRingHom ℚ)) c ∧
      ∃ h : C(T.ZeroSurgerySpace, ℝ),
        ∀ q, p (T.newTorus q) = q.2 * Circle.exp (h (T.newTorus q)) := by
  classical
  obtain ⟨x₀, a, gen, bas, S, hsm, haK, hrep, hbas, hS, -, -⟩ :=
    IsSeifertMatrix.exists_curves_off_knot hF hS₀
  -- the matrix in the sphere
  have hsphere : IsSphereSeifertMatrix k.toSphere S := by
    obtain ⟨G, μ, d, hG, hμ, hunit, ho, hds, hdb, hdS⟩ :=
      IsSeifertMatrix.exists_curves one_pos (S := S)
        ⟨F, ν, hF, x₀, a, bas, hsm, fun i => ⟨gen i, hrep i, hbas i⟩, hS⟩
    exact ⟨k, G, μ, Link.IsotopicB.refl _, ⟨hG, hμ, hunit, ho⟩, d, S, 1, hds, hdb, hdS,
      by rw [Matrix.det_one]; exact isUnit_one, by simp⟩
  obtain ⟨g₀, hType⟩ := hF.1
  have := hType.compactSpace
  have := hType.connectedSpace
  have : PathConnectedSpace F := pathConnectedSpace_of_surface hF.2.1 hF.2.2.1
  have hSeif : IsSeifertSurface k F := IsSeifertSurface.of_isOfType hType hF.2.1 hF.2.2.1
  -- the band, pushing the curves
  set Q : Set (EuclideanSpace ℝ (Fin 3)) := ⋃ i, range fun w => (a i w : EuclideanSpace ℝ (Fin 3))
      with hQdef
  have hQ : IsCompact Q := isCompact_iUnion fun i => isCompact_range (by fun_prop)
  have hQk : Disjoint Q k.carrier := disjoint_left.2 fun x hx => by
    obtain ⟨i, w, rfl⟩ := mem_iUnion.1 hx
    exact haK i w
  obtain ⟨T₀, δ, β, hzero, hδ, -, hβ, -, hpole, hrim, htor, hQβ⟩ :=
    hF.exists_band_toSphere hQ hQk one_pos
  have hkF : ∀ t, k 0 t ∈ F := hF.apply_mem 0
  have hband : IsExteriorBand T₀.toSphere β := ⟨hβ, hkF, hrim, htor⟩
  obtain ⟨p, hpb, hpo, hpn⟩ := hband.exists_levelMap
  -- the band in space
  let st : EuclideanSpace ℝ (Fin 3) ≃ₜ range (stereoInv : EuclideanSpace ℝ (Fin 3) → sphere
      (0 : EuclideanSpace ℝ (Fin 4)) 1) := isEmbedding_stereoInv.toHomeomorph
  let f : C(F × ℝ, EuclideanSpace ℝ (Fin 3)) :=
    ⟨fun q => st.symm ⟨(β q : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1), hpole q⟩,
        st.symm.continuous.comp
      ((continuous_subtype_val.comp β.continuous).subtype_mk _)⟩
  have hf : ∀ q, stereoInv (f q) = (β q : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) := fun q =>
    congrArg Subtype.val (st.apply_symm_apply ⟨(β q : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1),
        hpole q⟩)
  have hfQ : ∀ i w h, f (a i w, h) = (a i w : EuclideanSpace ℝ (Fin 3)) + (δ * (h / (1 + |h|))) • ν
      (a i w) :=
    fun i w h => stereoInv_injective ((hf _).trans (hQβ _ h (mem_iUnion.2 ⟨i, w, rfl⟩)))
  let D : CurveBand k F ν a :=
    { tube := T₀
      band := f
      shift := fun h => δ * (h / (1 + |h|))
      injective := fun q q' h => hβ.injective (Subtype.ext (by rw [← hf, ← hf, h]))
      knot_mem := hkF
      rim := fun x t hx => stereoInv_injective (by
        rw [hf, hrim x t 0 hx, Real.arctan_zero, Complex.ofReal_zero, zero_mul, Complex.exp_zero]
        rfl)
      notMem_openTube := fun q hq => by
        obtain ⟨l, z, hz, he⟩ := mem_iUnion.1 hq
        have h1 : stereoInv (f q) ∈ T₀.toSphere.openTube :=
          mem_iUnion.2 ⟨l, z, hz, congrArg stereoInv he⟩
        rw [hf] at h1
        exact (β q).2 h1
      torus := fun q hq => htor q.1 q.2 (by
        obtain ⟨z, hz, he⟩ := hq
        rw [← hf]
        exact ⟨z, hz, congrArg stereoInv he⟩)
      curves_notMem := haK
      continuous_shift := continuous_const.mul (continuous_id.div (by fun_prop) fun h => by
        positivity)
      shift_zero := by simp
      shift_pos := fun h hh => by positivity
      contDiff_curves := hsm
      contDiff_normal := hF.2.2.2.1
      band_curve := hfQ }
  -- the part of space in the surgery
  have hmem : ∀ x : ↥(T₀.closedTube)ᶜ, stereoInv (x : EuclideanSpace ℝ (Fin 3)) ∈
      T₀.toSphere.exterior := fun x hx => by
    obtain ⟨l, z, ⟨hz₁, hz₂⟩, he⟩ := mem_iUnion.1 hx
    exact x.2 (mem_iUnion.2 ⟨l, z, ⟨hz₁, ball_subset_closedBall hz₂⟩, stereoInv_injective he⟩)
  obtain ⟨e, he, heq⟩ := exists_isOpenEmbedding_toSurgery T₀
  have hp : ∀ i, ∀ s ∈ Ioo (-1 : ℝ) 1, ∀ w, p (e (D.levelCurve i s w)) = Circle.exp s := by
    intro i s hs w
    rw [heq _ (hmem _)]
    refine (congrArg (fun y => p (T₀.toSphere.toSurgery y)) (Subtype.ext ?_)).trans
      ((hpb (a i w, levelHeight s)).trans ?_)
    · exact hf _
    · rw [levelValue, two_mul_arctan_levelHeight hs]
  obtain ⟨μk, hμk, hμkl⟩ :=
    exists_linkingCocycle ((k.contDiff 0).of_le ENat.LEInfty.out) (k.periodic 0)
  obtain ⟨h, hh⟩ := ContinuousMap.exists_extension T₀.toSphere.isClosedEmbedding_newTorus
    ⟨fun q => Real.arcsin (q.2 : ℂ).im, by fun_prop⟩
  obtain ⟨O, hO⟩ := exists_isOrientation_zeroSurgerySpace T₀.toSphere hzero
  have hconn := pathConnectedSpace_zeroSurgerySpace T₀.toSphere
  obtain ⟨c, hc, hdual⟩ := D.exists_isLevelDual e hp he (O := O)
    (isPreconnected_compl_closedTube T₀) hO hSeif hS hμkl
    fun c h0 => exists_boundary_eq_loopChain T₀ c hμk hμkl h0
  refine ⟨T₀.toSphere, S, O, p, D.levelChain e, c, hsphere, hzero, hO, hconn, hc,
    fun s hs i => D.levelChain_mem e hp hs i, D.isLevelCylinder_levelChain e hp,
    fun R _ a₀ b₀ ha hb s hs x hx h0 => ?_, hdual, h, fun q => ?_⟩
  swap
  · rw [hpn, sideSquare_eq]
    exact congrArg (fun t => q.2 * Circle.exp t) (DFunLike.congr_fun hh q).symm
  have hsI : s ∈ Ioo (-1 : ℝ) 1 := Ioo_subset_Ioo ha hb hs
  refine hband.exists_isVanishingOn_levelBand hpb hpo hpn (by linarith [Real.two_le_pi])
    (by linarith [Real.two_le_pi]) (s := levelHeight s)
    (by rwa [two_mul_arctan_levelHeight hsI]) a bas (fun i => ⟨gen i, hrep i, hbas i⟩) hx
    fun i => ?_
  rw [← h0 i]
  refine congrArg _ (congrArg loopChain (ContinuousMap.ext fun w => ?_))
  show T₀.toSphere.toSurgery (β _) = e _
  rw [heq _ (hmem _)]
  exact congrArg T₀.toSphere.toSurgery (Subtype.ext (hf _).symm)

end Knot.HalfSolvable
