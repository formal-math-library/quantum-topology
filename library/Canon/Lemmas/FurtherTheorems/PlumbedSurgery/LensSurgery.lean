import Canon.GPPV.SurgerySum
import Canon.Lemmas.Checks.Plumbing.AttachedChain
import Canon.Lemmas.FurtherTheory.PlumbedComplement.Torus
import Canon.Lemmas.GukovManolescu.TorusPlumbing.Numbering
import Canon.Lemmas.Manifold3.OrientedSurgeryClosed
import Canon.Lemmas.Manifold3.SlamDunk.Basic
import Canon.Lemmas.Manifold3.SurgeryMapDiffeomorph
import Canon.Lemmas.Manifold3.SurgeryMapSnoc
import Canon.Lemmas.Manifold3.UnknotTwistSurgery
import Canon.Lemmas.Disproofs.GukovManolescu.LaplaceSurgery.SplitFraming
import Canon.Lemmas.Disproofs.GukovManolescu.LaplaceSurgery.StarSurgery
import Canon.Lemmas.Disproofs.GukovManolescu.LaplaceSurgery.TreeExists

/-!
# A surgery on the trefoil that is the plumbing of a point

The surgery with coefficient `5` on the knot of the plumbing tree of the trefoil is a lens space,
the plumbing of the point of weight `-5`.

## Main results

* `FurtherTheorems.PlumbedSurgery.exists_slamDunk`: the slam-dunk with framings.
* `FurtherTheorems.PlumbedSurgery.exists_isPlumbedKnotComplement_five`: the surgery on the trefoil.
-/

open Metric Knot Manifold3
open scoped Manifold ContDiff

noncomputable section

namespace FurtherTheorems.PlumbedSurgery

variable {n : ℕ} {L : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n} {T : Tube L}
  {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M}
  {g : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → M} {p q : Fin n → ℤ}

/-- **The slam-dunk with framings.**  The framing of the component `j` is raised by `k`, and the
rest of its coefficient goes to a meridian framed `m`. -/
theorem exists_slamDunk (hT : T.PreservesOrientation (Manifold.sphereOrientation 3))
    (hg : IsSurgeryMap (Manifold.sphereOrientation 3) T p q o g) (j : Fin n) (k m : ℤ) :
    ∃ (T' : Tube (T.withMeridianLink j)) (g' : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → M),
      T'.PreservesOrientation (Manifold.sphereOrientation 3) ∧
      (∀ i : Fin n, (T'.corePair i.castSucc).sphereLinkingNumber 0 1 =
        (T.corePair i).sphereLinkingNumber 0 1 + (Pi.single j k : Fin n → ℤ) i) ∧
      (T'.corePair (Fin.last n)).sphereLinkingNumber 0 1 = m ∧
      IsSurgeryMap (Manifold.sphereOrientation 3) T'
        (Fin.snoc (Function.update p j 0) (q j + m * (p j - k * q j)))
        (Fin.snoc (Function.update q j 1) (-(p j - k * q j))) o g' := by
  set T₁ := T.twist (Pi.single j k)
  have hT₁ : T₁.PreservesOrientation (Manifold.sphereOrientation 3) := fun i =>
    (Tube.twist_preserves_iff _).2 (hT i)
  obtain ⟨g', hg', -⟩ := (hg.twist (Pi.single j k)).exists_split j 0
  have hs := (hg' _ (T₁.splitTube j 0 hT₁) (T₁.splitTube_castSucc j 0 hT₁)
    (T₁.splitTube_last j 0 hT₁) (T₁.preservesOrientation_splitTube j 0 hT₁)).twist
      (Pi.single (Fin.last n) m)
  have hS := T₁.preservesOrientation_splitTube j 0 hT₁
  set T₂ := (T₁.splitTube j 0 hT₁).twist (Pi.single (Fin.last n) m)
  let T' := T₂.copy (T.withMeridianLink j) fun i t => by
    refine Fin.lastCases ?_ (fun a => ?_) i
    · rw [T.withMeridianLink_last, T₁.withMeridianLink_last]
      simp [T₁, Tube.twist_apply]
    · rw [T.withMeridianLink_castSucc, T₁.withMeridianLink_castSucc]
  have hfr : ∀ i, (T'.corePair i).sphereLinkingNumber 0 1 =
      ((T₁.splitTube j 0 hT₁).corePair i).sphereLinkingNumber 0 1 +
        (Pi.single (Fin.last n) m : Fin (n + 1) → ℤ) i := fun i =>
    (congrArg (fun K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 2 =>
      K.sphereLinkingNumber 0 1) (Link.ext fun _ _ => rfl)).trans
        (Tube.sphereLinkingNumber_corePair_twist_of_preservesOrientation hS _ i)
  refine ⟨T', g', fun i => (Tube.twist_preserves_iff _).2 (hS i), fun i => ?_, ?_, ?_⟩
  · rw [hfr, Pi.single_eq_of_ne (Fin.castSucc_ne_last i), add_zero,
      Disproofs.GukovManolescu.framing_splitTube_castSucc,
      Tube.sphereLinkingNumber_corePair_twist_of_preservesOrientation hT]
  · rw [hfr, Pi.single_eq_same, Disproofs.GukovManolescu.framing_splitTube_last, zero_add]
  · have h := hs.of_equiv T' (Equiv.refl _) fun i x => rfl
    convert h using 1
    · funext i
      simp only [Function.comp_apply, Equiv.refl_apply]
      refine Fin.lastCases ?_ (fun a => ?_) i
      · rw [Fin.snoc_last, Fin.snoc_last, Fin.snoc_last, Pi.single_eq_same, Pi.single_eq_same]
        ring
      · rw [Fin.snoc_castSucc, Fin.snoc_castSucc, Pi.single_eq_of_ne (Fin.castSucc_ne_last a),
          zero_mul, sub_zero]
        rcases eq_or_ne a j with rfl | ha
        · rw [Function.update_self, Function.update_self]
        · rw [Function.update_of_ne ha, Function.update_of_ne ha, Pi.single_eq_of_ne ha, zero_mul,
            sub_zero]
    · funext i
      simp only [Function.comp_apply, Equiv.refl_apply]
      refine Fin.lastCases ?_ (fun a => ?_) i
      · rw [Fin.snoc_last, Fin.snoc_last, Pi.single_eq_same, zero_mul, zero_sub]
      · rw [Fin.snoc_castSucc, Fin.snoc_castSucc]

open Disproofs.GukovManolescu Plumbing

/-- The linking matrix of the star of the trefoil. -/
theorem linkingMatrix_trefoil : (twoLegStar (l₁ := 0) (l₂ := 0) ![-2] ![-3]).linkingMatrix =
    !![-1, 1, 1; 1, -2, 0; 1, 0, -3] := by
  ext i j
  simp only [Graph.linkingMatrix, Matrix.of_apply, twoLegStar, Graph.attachChain,
    SimpleGraph.sup_adj, SimpleGraph.map_adj, SimpleGraph.edge_adj, SimpleGraph.bot_adj,
    SimpleGraph.pathGraph_adj, false_and, false_or, exists_false]
  fin_cases i <;> fin_cases j <;> decide

/-- **Four circles with two surgeries.**  The surgery on the first three is the 3-sphere, that on
all four is the plumbing of the point of weight `-5`. -/
theorem exists_twoSurgeries :
    ∃ (L : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 4) (T : Tube L) (N : Type)
      (_ : TopologicalSpace N) (_ : ChartedSpace (EuclideanSpace ℝ (Fin 3)) N)
      (_ : IsManifold (𝓡 3) ∞ N) (oN : Manifold.Orientation (𝓡 3) N)
      (g₁ : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
      (g₂ : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → N),
      IsMeridianTree L (fun i => if i ≤ 1 then 0 else 1) ∧
      (∀ t, L 0 t = SphereTube.greatCircle 0 t) ∧
      T.PreservesOrientation (Manifold.sphereOrientation 3) ∧
      (∀ i, (T.corePair i).sphereLinkingNumber 0 1 = (![-3, -1, -2, -1] : Fin 4 → ℤ) i) ∧
      IsSurgeryMap (Manifold.sphereOrientation 3) (T.sublink Fin.castSuccEmb) 0 1
        (Manifold.sphereOrientation 3) g₁ ∧
      IsSurgeryMap (Manifold.sphereOrientation 3) T 0 1 oN g₂ ∧
      ∃ (L' : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) (V : Tube L')
        (φ : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → N),
        (singleVertex (-5)).IsPlumbingPresentation V oN φ := by
  set T₀ := (SphereTube.tube (-1)).twist (fun _ => -2)
  have hT₀ : T₀.PreservesOrientation (Manifold.sphereOrientation 3) := fun i =>
    (Tube.twist_preserves_iff _).2 (SphereTube.preservesOrientation_tube (-1) i)
  have fT₀ : ∀ i, (T₀.corePair i).sphereLinkingNumber 0 1 = -3 := fun i => by
    rw [Tube.sphereLinkingNumber_corePair_twist_of_preservesOrientation
      (SphereTube.preservesOrientation_tube (-1)), Fin.fin_one_eq_zero i,
      SphereTube.sphereLinkingNumber_corePair_tube]
    norm_num
  have h1 := UnknotSurgery.isSurgeryMap_unknotTwist.twist fun _ => -2
  obtain ⟨N, _, _, _, oN, hN⟩ := exists_isOrientedDehnSurgery_sphere T₀ hT₀
    (p := fun _ => -2) (q := fun _ => 1) fun _ => isCoprime_one_right
  obtain ⟨g, h2⟩ := (isOrientedDehnSurgery_iff_exists_isSurgeryMap _ _ _ _ _).1 hN
  have tree₀ : IsMeridianTree (SphereTube.greatCircle) (fun i => if i ≤ 1 then 0 else 1) :=
    fun i hi => absurd (by omega) hi
  -- the 3-sphere
  obtain ⟨A₁, a₁, hA₁, fA₁, fA₁', sA₁⟩ := exists_slamDunk hT₀ h1 0 0 (-1)
  obtain ⟨A₂, a₂, hA₂, fA₂, fA₂', sA₂⟩ := exists_slamDunk hA₁ sA₁ 1 0 (-2)
  -- the lens space
  obtain ⟨B₁, b₁, hB₁, fB₁, fB₁', sB₁⟩ := exists_slamDunk hT₀ h2 0 0 0
  obtain ⟨B₂, b₂, hB₂, fB₂, fB₂', sB₂⟩ := exists_slamDunk hB₁ sB₁ 1 0 (-2)
  obtain ⟨B₃, b₃, hB₃, fB₃, fB₃', sB₃⟩ := exists_slamDunk hB₂ sB₂ 1 (-1) (-1)
  have treeA := isMeridianTree_withMeridianLink (isMeridianTree_withMeridianLink tree₀ hT₀ (j := 0)
    rfl) hA₁ (j := 1) rfl
  have treeB := isMeridianTree_withMeridianLink (isMeridianTree_withMeridianLink
    (isMeridianTree_withMeridianLink tree₀ hT₀ (j := 0) rfl) hB₁ (j := 1) rfl) hB₂ (j := 1) rfl
  have hroot : ∀ t, (B₂.withMeridianLink 1) 0 t = SphereTube.greatCircle 0 t := fun t =>
    (B₂.withMeridianLink_castSucc 1 0 t).trans ((B₁.withMeridianLink_castSucc 1 0 t).trans
      (T₀.withMeridianLink_castSucc 0 0 t))
  have hrootA : ∀ t, (A₁.withMeridianLink 1) 0 t = SphereTube.greatCircle 0 t := fun t =>
    (A₁.withMeridianLink_castSucc 1 0 t).trans (T₀.withMeridianLink_castSucc 0 0 t)
  have hfr : ∀ i, (B₃.corePair i).sphereLinkingNumber 0 1 = (![-3, -1, -2, -1] : Fin 4 → ℤ) i := by
    have e₀ := (fB₃ 0).trans (congrArg (· + _) ((fB₂ 0).trans (congrArg (· + _) (fB₁ 0))))
    have e₁ := (fB₃ 1).trans (congrArg (· + _) ((fB₂ 1).trans (congrArg (· + _) fB₁')))
    have e₂ := (fB₃ 2).trans (congrArg (· + _) fB₂')
    intro i
    fin_cases i
    · exact e₀.trans (by rw [fT₀]; rfl)
    · exact e₁.trans (by rfl)
    · exact e₂.trans (by rfl)
    · exact fB₃'
  have hB : IsSurgeryMap (Manifold.sphereOrientation 3) B₃ 0 1 oN b₃ := by
    have h := (sB₃.neg_coefficient 2).neg_coefficient 3
    convert h using 1
    · funext i
      fin_cases i <;> rfl
    · funext i
      fin_cases i <;> rfl
  have hA :
      IsSurgeryMap (Manifold.sphereOrientation 3) A₂ 0 1 (Manifold.sphereOrientation 3) a₂ := by
    convert sA₂ using 1
    · funext i
      fin_cases i <;> rfl
    · funext i
      fin_cases i <;> rfl
  have treeB' : IsMeridianTree ((B₂.withMeridianLink 1).sublink Fin.castSuccEmb)
      (fun i => if i ≤ 1 then 0 else 1) :=
    isMeridianTree_sublink treeB _ (Fin.strictMono_castSucc) fun i hi =>
      ⟨(treeB i.castSucc hi).1, rfl⟩
  obtain ⟨Φ, hΦ, hΦL⟩ := exists_diffeomorph_of_isMeridianTree treeB' treeA
    ⟨Diffeomorph.refl _ _ _, Manifold.Orientation.Preserves.id _, fun t =>
      (hroot t).trans (hrootA t).symm⟩
  obtain ⟨g₁, hg₁⟩ := exists_isSurgeryMap_of_diffeomorph hΦ hΦL
    (T := B₃.sublink Fin.castSuccEmb) (fun i => hB₃ i.castSucc) (fun i => by
      have e : (B₃.sublink Fin.castSuccEmb).corePair i = B₃.corePair i.castSucc := rfl
      rw [e, hfr]
      fin_cases i
      · exact (((fA₂ 0).trans (congrArg (· + _) (fA₁ 0))).trans (by rw [fT₀]; rfl)).symm
      · exact ((fA₂ 1).trans (congrArg (· + _) fA₁')).symm
      · exact fA₂'.symm) hA
  refine ⟨_, B₃, N, inferInstance, inferInstance, inferInstance, oN, g₁, b₃, treeB, hroot, hB₃,
    hfr, hg₁, hB, _, T₀.twist fun _ => -2, g, ⟨?_, fun i => ?_⟩, ?_, ?_⟩
  · exact tree₀.isChainedLink (Function.Embedding.refl _) strictMono_id
      (fun i hi => absurd (by omega) hi) (fun i _ t => by rw [Fin.fin_one_eq_zero i]; rfl) 1
      (fun i t => rfl) SimpleGraph.IsTree.of_subsingleton fun i j hi => absurd (by omega) hi
  · rw [Tube.sphereLinkingNumber_corePair_twist_of_preservesOrientation hT₀, fT₀]
    rfl
  · ext i j
    obtain rfl : i = 0 := Subsingleton.elim i 0
    obtain rfl : j = 0 := Subsingleton.elim j 0
    simp [Link.linkingMatrix, Graph.linkingMatrix]
  · exact h2.twist _

/-- **A surgery on the trefoil that is a lens space.**  The distinguished vertex of the plumbing
tree of the positive trefoil gives a knot of the 3-sphere with its Seifert framing.  The surgery on
it with coefficient `5` is the plumbing of the point of weight `-5`. -/
theorem exists_isPlumbedKnotComplement_five (h : IsTorusKnotLegs 2 3 ![-2] ![-3]) :
    ∃ (K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) (U : Tube K) (N : Type)
      (_ : TopologicalSpace N) (_ : ChartedSpace (EuclideanSpace ℝ (Fin 3)) N)
      (_ : IsManifold (𝓡 3) ∞ N) (oN : Manifold.Orientation (𝓡 3) N),
      FurtherTheory.IsPlumbedKnotComplement (twoLegGraph h) (Fin.last 3)
        (Manifold.sphereOrientation 3) U ∧ U.IsZeroFramed ∧
      IsOrientedDehnSurgery (Manifold.sphereOrientation 3) U (fun _ => 5) (fun _ => 1) oN ∧
      ∃ (L' : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) (V : Tube L')
        (φ : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → N),
        (singleVertex (-5)).IsPlumbingPresentation V oN φ := by
  obtain ⟨L, T, N, _, _, _, oN, g₁, g₂, tree, root, hT, fT, h₁, h₂, L', V, φ, hV, hVΓ, hφ⟩ :=
    exists_twoSurgeries
  -- the circles in the order of the vertices, the last one framed `-6`
  let π : Equiv.Perm (Fin 4) := ⟨![1, 2, 0, 3], ![2, 0, 1, 3], by decide, by decide⟩
  have hT' : (T.twist (Pi.single (Fin.last 3) (-5))).PreservesOrientation
      (Manifold.sphereOrientation 3) := fun i => (Tube.twist_preserves_iff _).2 (hT i)
  set T' := (T.twist (Pi.single (Fin.last 3) (-5))).sublink π.toEmbedding
  have hT'o : T'.PreservesOrientation (Manifold.sphereOrientation 3) := fun i => hT' (π i)
  set G := (twoLegStar ![-2] ![-3]).attachChain (starCentre 0 0) ![-6]
  have hG : IsPlumbingLink G T' := by
    refine ⟨tree.isChainedLink (Function.Embedding.refl _) strictMono_id
      (fun i hi => ⟨⟨_, (tree i hi).1.trans i.isLt⟩, rfl⟩)
      (fun i hi t => by obtain rfl : i = 0 := Fin.ext hi; exact root t) π.symm
      (fun i t => show L (π (π.symm i)) t = L i t by rw [π.apply_symm_apply])
      (Checks.AttachedChain.isTree_attachChain _ _ _ (Checks.AttachedChain.isTree_attachChain _ _ _
        (Checks.AttachedChain.isTree_attachChain _ _ _ .of_subsingleton))) fun i j hi hj => ?_,
      fun i => ?_⟩
    · have hj' : j.val = if i.val ≤ 1 then 0 else 1 := hj
      have h1 : G.graph.Adj 2 0 := (Graph.adj_attachChain_castAdd_castAdd ..).2
        ((Graph.adj_attachChain_castAdd_natAdd _ _ _ _ 0).2 ⟨rfl, rfl⟩).symm
      have h2 : G.graph.Adj 0 1 := (Graph.adj_attachChain_castAdd_castAdd ..).2
        ((Graph.adj_attachChain_castAdd_castAdd ..).2
          ((Graph.adj_attachChain_castAdd_natAdd _ _ _ 0 0).2 ⟨rfl, rfl⟩))
      have h3 : G.graph.Adj 0 3 := (Graph.adj_attachChain_castAdd_natAdd _ _ _ _ 0).2 ⟨rfl, rfl⟩
      fin_cases i
      · exact absurd rfl hi
      · obtain rfl : j = 0 := Fin.ext hj'
        exact h1
      · obtain rfl : j = 1 := Fin.ext hj'
        exact h2
      · obtain rfl : j = 1 := Fin.ext hj'
        exact h3
    · refine (Tube.sphereLinkingNumber_corePair_twist_of_preservesOrientation hT _ (π i)).trans ?_
      rw [fT]
      fin_cases i <;> rfl
  have hg₁ : IsSurgeryMap (Manifold.sphereOrientation 3)
      (T'.sublink (Fin.succAboveEmb (Fin.last 3))) 0 1 (Manifold.sphereOrientation 3) g₁ := by
    let ρ : Equiv.Perm (Fin 3) := ⟨![1, 2, 0], ![2, 0, 1], by decide, by decide⟩
    refine h₁.of_equiv _ ρ ?_
    rintro i ⟨t, w⟩
    have e : π (Fin.succAbove (Fin.last 3) i) = (ρ i).castSucc := by revert i; decide
    change T.twist (Pi.single (Fin.last 3) (-5)) (π (Fin.succAbove (Fin.last 3) i)) (t, w) =
      T (ρ i).castSucc _
    rw [e, Tube.twist_apply, Pi.single_eq_of_ne (Fin.castSucc_ne_last _)]
    simp
  obtain ⟨K, U, hU, hU'⟩ := hg₁.exists_pushedTube hT'o (Fin.succAbove_ne (Fin.last 3))
  obtain ⟨N', _, _, _, oN', hN'⟩ := exists_isOrientedDehnSurgery_sphere U hU
    (p := fun _ => 5) (q := fun _ => 1) fun _ => isCoprime_one_right
  have hK : FurtherTheory.IsPlumbedKnotComplement G (Fin.last 3) (Manifold.sphereOrientation 3) U :=
    ⟨_, T', g₁, hG, hT'o, hg₁, fun t w _ => hU' 0 _⟩
  have hdet : (twoLegStar (l₁ := 0) (l₂ := 0) ![-2] ![-3]).linkingMatrix.det ≠ 0 := by
    rw [linkingMatrix_trefoil]
    decide
  refine ⟨K, U, N', inferInstance, inferInstance, inferInstance, oN', hK,
    U.isZeroFramed_iff_sphereLinkingNumber_corePair.2 fun i => ?_, hN', ?_⟩
  · obtain rfl : i = 0 := Subsingleton.elim _ _
    have e := hK.framing_eq hdet
    rw [FurtherTheory.inv_linkingMatrix_twoLegStar (by norm_num) (by norm_num) h hdet] at e
    norm_num at e
    exact e
  obtain ⟨ψ, hψ⟩ := (isOrientedDehnSurgery_iff_exists_isSurgeryMap _ _ _ _ _).1 hN'
  have h₃ : IsSurgeryMap (Manifold.sphereOrientation 3) T 0 1 oN' (ψ ∘ g₁) := by
    have h := (h₁.snoc (T := T.twist (Pi.single (Fin.last 3) (-5))) hT' (fun i x => by
      obtain ⟨t, w⟩ := x
      rw [Tube.twist_apply, Pi.single_eq_of_ne (Fin.castSucc_ne_last _)]
      simp) (fun x => hU' 0 x) hψ).twist (Pi.single (Fin.last 3) 5)
    convert h.of_equiv T (Equiv.refl _) fun i x => ?_ using 1
    · funext i
      fin_cases i <;> rfl
    · funext i
      fin_cases i <;> rfl
    · obtain ⟨t, w⟩ := x
      rw [Equiv.refl_apply, Tube.twist_apply, Tube.twist_apply, ← mul_assoc, ← Complex.exp_add]
      refine congrArg (fun z => T i (t, z)) ?_
      rcases eq_or_ne i (Fin.last 3) with rfl | hi
      · simp
      · rw [Pi.single_eq_of_ne hi, Pi.single_eq_of_ne hi]
        simp
  obtain ⟨Ψ, hΨ, -⟩ := Export.SphereGluing.exists_diffeomorph_of_isSurgeryMap h₂ h₃
  exact ⟨L', V, _, hV, hVΓ, hφ.comp_diffeomorph Ψ hΨ⟩

end FurtherTheorems.PlumbedSurgery

end
