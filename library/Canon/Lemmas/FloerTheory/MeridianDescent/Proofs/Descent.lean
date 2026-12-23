/-
As many towers as elements of the first homology.
-/
import Canon.Bridge.Proofs.Export.Surgery.SplitPresentation
import Canon.Lemmas.FloerTheory.InfinityLarge.Proofs.LargeCount
import Canon.Lemmas.FloerTheory.InfinityMirror.Proofs.TowerCount
import Canon.Lemmas.FloerTheory.LargeSurgery.Proofs.LowerBound
import Canon.Lemmas.FloerTheory.LargeSurgery.Proofs.OneTower
import Canon.Lemmas.FloerTheory.LargeSurgery.Proofs.Uniform
import Canon.Lemmas.FloerTheory.LargeSurgery.TotalIndex.Proofs.Sphere
import Canon.Lemmas.FloerTheory.MeridianDescent.Proofs.SeifertMap
import Canon.Lemmas.FloerTheory.SlopeFillings.Coefficients
import Canon.Lemmas.FloerTheory.SlopeFillings.Reversed
import Canon.Lemmas.FloerTheory.SurgeryChain.RationalSphere
import Canon.Lemmas.FloerTheory.UpperBound.Proofs.Descent
import Canon.Lemmas.Kirby.TubeTrace

/-!
# Counts that are the order of the first homology

Let a count of closed oriented 3-manifolds be invariant, one on the 3-sphere, subadditive in
surgery triangles, blind to the orientation, and under a positive surgery on a Seifert framed tube
at least multiply by the coefficient.  A component linking no other, with coefficient `2`, at
least doubles it, and by the dual knot, with the orientation reversed if needed, a surgery with
coefficient `±1` does not raise it.  Hence an integral homology sphere, a surgery on an
algebraically split link with coefficients `±1`, has count at most one, and every rational
homology sphere at most the order of its first homology.  So a count which is also at least the
order equals it, as does the number of towers modulo two, which gives each structure one tower.

## Main results

* `FloerTheory.MeridianDescent.count_le_of_unit_surgery`
* `FloerTheory.MeridianDescent.count_eq_firstHomologyOrder`
* `FloerTheory.MeridianDescent.towerCount_eq_firstHomologyOrder`
* `FloerTheory.MeridianDescent.holdsForGenericPath_infinity_equiv_laurent`
-/

open scoped Manifold ContDiff
open Set Metric Manifold3
open FloerTheory.InfinityLarge

noncomputable section

namespace FloerTheory.MeridianDescent

variable (n : BordismB.ClosedOrientedManifold 3 → ℤ)

section Unit

variable
  (hneg : ∀ M : BordismB.ClosedOrientedManifold 3, IsRationalHomologySphere (𝓡 3) M.carrier →
    n { carrier := M.carrier, orientation := -M.orientation } = n M)
  (hlarge : ∀ (Y N : BordismB.ClosedOrientedManifold 3) (K : Knot.Link (𝓡 3) Y.carrier 1)
    (T : Knot.Tube K) (u : C(↥K.complement, Circle)) (c : ℕ),
    IsRationalHomologySphere (𝓡 3) Y.carrier → T.PreservesOrientation Y.orientation →
    IsSeifertMap T u → 0 < c →
    IsOrientedDehnSurgery Y.orientation T (fun _ => (c : ℤ)) (fun _ => 1) N.orientation →
    (c : ℤ) * n Y ≤ n N)
  {Y N : BordismB.ClosedOrientedManifold 3} {K : Knot.Link (𝓡 3) Y.carrier 1} {T : Knot.Tube K}
  {u : C(↥K.complement, Circle)}

include hneg hlarge

/-- **Surgeries with coefficient `±1` do not raise the count.** -/
theorem count_le_of_unit_surgery (hY : IsRationalHomologySphere (𝓡 3) Y.carrier)
    (hu : IsSeifertMap T u) {e : ℤ} (he : e = 1 ∨ e = -1)
    (hN : IsOrientedDehnSurgery Y.orientation T (fun _ => e) (fun _ => 1) N.orientation) :
    n N ≤ n Y := by
  have hNq := (firstHomologyOrder_of_isSeifertMap hY hN.2.1 hu hN).2
    (by rcases he with rfl | rfl <;> decide)
  obtain ⟨K', U, v, hU, hv, hback⟩ := exists_isSeifertMap_dual hu he hN
  rcases he with rfl | rfl
  · obtain ⟨v', hv'⟩ := exists_isSeifertMap_conj hv
    have h := hlarge { carrier := N.carrier, orientation := -N.orientation }
      { carrier := Y.carrier, orientation := -Y.orientation } K' U.conj v' 1 hNq
      (fun i => Knot.Tube.conj_preserves_neg (hU i)) hv' one_pos
      (by simpa using SlopeFillings.isOrientedDehnSurgery_reversed hback)
    rwa [hneg Y hY, hneg N hNq, Nat.cast_one, one_mul] at h
  · have h := hlarge N Y K' U v 1 hNq hU hv one_pos (by simpa using hback)
    rwa [Nat.cast_one, one_mul] at h

end Unit

section Split

variable {m : ℕ} {L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (m + 1)}
  {T : Knot.Tube L}

omit n in
/-- A component of a zero-framed tube which links no other: its column vanishes. -/
theorem mulVec_single_last_eq_zero (hT : T.IsZeroFramed)
    (hlk : ∀ i : Fin m, L.sphereLinkingNumber (Fin.last m) i.castSucc = 0) (f : Fin m → ℤ) :
    (surgeryRelationMatrix T (Fin.snoc f 0) fun _ => 1).mulVec (Fin.snoc (fun _ => 0) 1) =
      Pi.single (Fin.last m) 0 := by
  have hcore := (T.isZeroFramed_iff_corePair).1 hT
  funext j
  rw [Pi.single_zero, Pi.zero_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_castSucc]
  simp only [Fin.snoc_castSucc, Fin.snoc_last, mul_zero, mul_one, Finset.sum_const_zero, zero_add,
    surgeryRelationMatrix_apply]
  induction j using Fin.lastCases with
  | last =>
    rw [if_pos rfl, Fin.snoc_last, Knot.Link.linkingMatrix_apply_self, hcore, one_mul, add_zero]
  | cast j =>
    rw [if_neg (Fin.castSucc_ne_last j),
      Knot.Link.linkingMatrix_apply_of_ne _ _ (Fin.castSucc_ne_last j),
      Knot.Link.sphereLinkingNumber_symm, hlk, one_mul, add_zero]

end Split

variable
  (hdiffeo : ∀ M N : BordismB.ClosedOrientedManifold 3,
    (∃ φ : M.carrier ≃ₘ⟮𝓡 3, 𝓡 3⟯ N.carrier, M.orientation.Preserves N.orientation φ) →
    n M = n N)
  (hsphere : n { carrier := sphere (0 : EuclideanSpace ℝ (Fin 4)) 1,
                 orientation := Manifold.sphereOrientation 3 } = 1)
  (hneg : ∀ M : BordismB.ClosedOrientedManifold 3, IsRationalHomologySphere (𝓡 3) M.carrier →
    n { carrier := M.carrier, orientation := -M.orientation } = n M)
  (hlarge : ∀ (Y N : BordismB.ClosedOrientedManifold 3) (K : Knot.Link (𝓡 3) Y.carrier 1)
    (T : Knot.Tube K) (u : C(↥K.complement, Circle)) (c : ℕ),
    IsRationalHomologySphere (𝓡 3) Y.carrier → T.PreservesOrientation Y.orientation →
    IsSeifertMap T u → 0 < c →
    IsOrientedDehnSurgery Y.orientation T (fun _ => (c : ℤ)) (fun _ => 1) N.orientation →
    (c : ℤ) * n Y ≤ n N)

include hdiffeo hsphere hneg hlarge

/-- **Surgeries on algebraically split links with coefficients `±1` have count at most one.** -/
theorem isRationalHomologySphere_and_count_le_one :
    ∀ (m : ℕ) (J : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m) (U : Knot.Tube J)
      (f : Fin m → ℤ) (N : BordismB.ClosedOrientedManifold 3), U.IsZeroFramed →
      (∀ i j, i ≠ j → J.sphereLinkingNumber i j = 0) → (∀ i, f i = 1 ∨ f i = -1) →
      IsOrientedDehnSurgery (Manifold.sphereOrientation 3) U f (fun _ => 1) N.orientation →
      IsRationalHomologySphere (𝓡 3) N.carrier ∧ n N ≤ 1 := by
  intro m
  induction m with
  | zero =>
    intro J U f N _ _ _ hN
    have h₀ := isOrientedDehnSurgery_one_zero (Manifold.sphereOrientation 3) U hN.2.1
    rw [Subsingleton.elim f fun _ => 1,
      Subsingleton.elim (fun _ : Fin 0 => (1 : ℤ)) fun _ => 0] at hN
    rw [Subsingleton.elim (fun _ : Fin 0 => (1 : ℤ)) fun _ => 0] at h₀
    let Y : BordismB.ClosedOrientedManifold 3 :=
      { carrier := sphere (0 : EuclideanSpace ℝ (Fin 4)) 1,
        orientation := Manifold.sphereOrientation 3 }
    obtain ⟨φ, hφ⟩ := h₀.exists_diffeomorph hN
    refine ⟨(isRationalHomologySphere_iff_of_homeomorph φ.toHomeomorph).1
      (FloerAnalysis.isRationalHomologySphere_of_homeomorph_sphere (Homeomorph.refl _)), ?_⟩
    rw [← hdiffeo Y N ⟨φ, hφ⟩, hsphere]
  | succ m ih =>
    intro J U f N hU hJ hf hN
    obtain ⟨M, hM⟩ := exists_closed_isOrientedDehnSurgery
      { carrier := sphere (0 : EuclideanSpace ℝ (Fin 4)) 1,
        orientation := Manifold.sphereOrientation 3 }
      (U.sublink Fin.castSuccEmb) (fun j => hN.2.1 _) (p := f ∘ Fin.castSuccEmb)
      (q := fun _ => 1) fun _ => isCoprime_one_right
    have hU' : (U.sublink Fin.castSuccEmb).IsZeroFramed := by
      rw [Knot.Tube.isZeroFramed_iff_corePair]
      intro i
      rw [Knot.Tube.corePair_sublink]
      exact (U.isZeroFramed_iff_corePair).1 hU _
    obtain ⟨hMq, hMn⟩ := ih _ _ _ M hU' (fun i j hij => by
      rw [Knot.Link.sphereLinkingNumber_sublink]
      exact hJ _ _ ((Fin.castSuccEmb).injective.ne hij)) (fun i => hf _) hM
    obtain ⟨K, V, u, hV, hu, hW⟩ := exists_isSeifertMap (T := U) hN.2.1 hM (fun _ => 0) (c := 0)
      (mulVec_single_last_eq_zero hU (fun i => hJ _ _ (Fin.castSucc_ne_last i).symm) _)
    obtain ⟨W, hW, φ, hφ⟩ := hW (f (Fin.last m)) N (by
      convert hN using 1
      funext i
      refine Fin.lastCases ?_ (fun i => ?_) i <;> simp)
    rw [add_zero] at hW
    refine ⟨(isRationalHomologySphere_iff_of_homeomorph φ.toHomeomorph).1
      ((firstHomologyOrder_of_isSeifertMap hMq hV hu hW).2
        (by rcases hf (Fin.last m) with h | h <;> omega)), ?_⟩
    rw [← hdiffeo W N ⟨φ, hφ⟩]
    exact (count_le_of_unit_surgery n hneg hlarge hMq hu (hf _) hW).trans hMn

/-- **A count is the order of the first homology.** -/
theorem count_eq_firstHomologyOrder
    (htri : ∀ (Y N N' : BordismB.ClosedOrientedManifold 3) (K : Knot.Link (𝓡 3) Y.carrier 1)
      (T : Knot.Tube K) (a : ℤ), IsRationalHomologySphere (𝓡 3) Y.carrier →
      IsRationalHomologySphere (𝓡 3) N.carrier → IsRationalHomologySphere (𝓡 3) N'.carrier →
      IsOrientedDehnSurgery Y.orientation T (fun _ => a) (fun _ => 1) N.orientation →
      IsOrientedDehnSurgery Y.orientation T (fun _ => a + 1) (fun _ => 1) N'.orientation →
      n N' ≤ n Y + n N)
    (hlow : ∀ M : BordismB.ClosedOrientedManifold 3, IsRationalHomologySphere (𝓡 3) M.carrier →
      (firstHomologyOrder M.carrier : ℤ) ≤ n M)
    {M : BordismB.ClosedOrientedManifold 3} (hM : IsRationalHomologySphere (𝓡 3) M.carrier) :
    n M = firstHomologyOrder M.carrier := by
  refine le_antisymm (UpperBound.count_le_firstHomologyOrder n hdiffeo htri ?_ ?_ hM) (hlow M hM)
  · intro M hM hone
    have hMi : IsIntegralHomologySphere (𝓡 3) M.carrier :=
      ⟨hM.1, hM.2.1, hM.2.2.1, hM.2.2.2.1, hM.2.2.2.2.1, (Nat.card_eq_one_iff_unique.1 hone).1⟩
    obtain ⟨m, J, ⟨hJ, hf⟩, hs⟩ := Export.exists_isAdmissible_isSurgery M.orientation hMi
    obtain ⟨U, hU, hUo, -⟩ := Knot.Tube.exists_isZeroFramed_preservesOrientation_sphere J.toLink
      isOpen_univ (subset_univ _)
    obtain ⟨N, hN⟩ := exists_closed_isOrientedDehnSurgery
      { carrier := sphere (0 : EuclideanSpace ℝ (Fin 4)) 1,
        orientation := Manifold.sphereOrientation 3 }
      U hUo (p := J.framing) (q := fun _ => 1) fun _ => isCoprime_one_right
    obtain ⟨h, g, h1, h2, h3⟩ :=
      Kirby.Trace.exists_homeomorph_boundary_twist_of_isOrientedDehnSurgery hN
    have hNs : Kirby.IsSurgery J N.carrier N.orientation :=
      ⟨inferInstance, U.twist J.framing, fun i => by
        rw [Knot.Tube.sphereLinkingNumber_corePair_twist_of_preservesOrientation hUo J.framing i,
          (U.isZeroFramed_iff_corePair).1 hU i, zero_add], h, g, h1, h2, h3⟩
    obtain ⟨φ, hφ⟩ := Export.diffeomorphic_of_isSurgery hNs hs
    rw [← hdiffeo N M ⟨φ, hφ⟩]
    exact (isRationalHomologySphere_and_count_le_one n hdiffeo hsphere hneg hlarge m _ U _ N hU hJ
      hf hN).2
  · intro m J T f M N hT hlk hf hM hN hMq _
    obtain ⟨K, V, u, hV, hu, hW⟩ := exists_isSeifertMap (T := T) hN.2.1 hM (fun _ => 0) (c := 0)
      (mulVec_single_last_eq_zero hT hlk _)
    obtain ⟨W, hW, φ, hφ⟩ := hW 2 N (by
      convert hN using 1
      funext i
      refine Fin.lastCases ?_ (fun i => ?_) i <;> simp [hf])
    rw [← hdiffeo W N ⟨φ, hφ⟩]
    exact hlarge M W K V u 2 hMq hV hu two_pos (by simpa using hW)

omit n hdiffeo hsphere hneg hlarge in
/-- **As many towers as elements of the first homology.** -/
theorem towerCount_eq_firstHomologyOrder {M : BordismB.ClosedOrientedManifold 3}
    (hM : IsRationalHomologySphere (𝓡 3) M.carrier) :
    LargeSurgery.towerCount M = firstHomologyOrder M.carrier :=
  count_eq_firstHomologyOrder _ LargeSurgery.towerCount_congr LargeSurgery.towerCount_sphere
    InfinityMirror.towerCount_neg
    (fun Y N K T u c hY ho hu hc hN =>
      mul_towerCount_le Y hY ho hu LargeSurgery.exists_towerCount_eq_mul (fun a ha W hW => by
        obtain ⟨h₁, h₂⟩ := firstHomologyOrder_of_isSeifertMap hY ho hu hW
        exact ⟨h₂ (by omega), by rwa [Int.natAbs_natCast] at h₁⟩) hc hN)
    (fun Y N N' K T a hY _ _ h h' => by
      have := hY.2.2.2.2.1
      exact LargeSurgery.towerCount_triangle Y N N' h h')
    LargeSurgery.firstHomologyOrder_le_towerCount hM

omit n hdiffeo hsphere hneg hlarge in
open HeegaardFloer FloerAnalysis FloerAnalysis.GradedTower FloerAnalysis.FlavourLevels Polynomial
  LaurentPolynomial in
/-- **One tower modulo two in each structure** of a rational homology sphere, on every diagram. -/
theorem holdsForGenericPath_infinity_equiv_laurent {Y : Type} [TopologicalSpace Y] [T2Space Y]
    [CompactSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
    {o : Manifold.Orientation (𝓡 3) Y} (hY : IsRationalHomologySphere (𝓡 3) Y)
    (t : Manifold.VectorFieldClass (𝓡 3) Y) (D : AnalyticDiagram o) (hg : 0 < D.genus) :
    D.HoldsForGenericPath fun J =>
      (∀ v, levelDifferential (fun x y : D.spinGenerators t => levelCount SymmetricProductSpace.mk
          (range ∘ D.lower) (range ∘ D.upper) D.basepoint J (x.1 : D.SymProduct)
          (y.1 : D.SymProduct)) Flavour.infinity.levels
        (levelDifferential (fun x y : D.spinGenerators t => levelCount SymmetricProductSpace.mk
          (range ∘ D.lower) (range ∘ D.upper) D.basepoint J (x.1 : D.SymProduct)
          (y.1 : D.SymProduct)) Flavour.infinity.levels v) = 0) ∧
      Nonempty (levelHomology (fun x y : D.spinGenerators t => levelCount SymmetricProductSpace.mk
          (range ∘ D.lower) (range ∘ D.upper) D.basepoint J (x.1 : D.SymProduct)
          (y.1 : D.SymProduct)) Flavour.infinity.levels ≃ₗ[(ZMod 2)[X]] (ZMod 2)[T;T⁻¹]) :=
  LargeSurgery.holdsForGenericPath_infinity_equiv_laurent hY
    (towerCount_eq_firstHomologyOrder (M := { carrier := Y, orientation := o }) hY) t D hg

end FloerTheory.MeridianDescent
