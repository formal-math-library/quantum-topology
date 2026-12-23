/-
Lemmas only: the hat homology of a link over any ring is read on every diagram.
-/
import Canon.Lemmas.ComparisonTheorems.HatHomology.Proofs.Assembly
import Canon.Lemmas.FurtherNotions.KnotFloer.LinkHomology.Proofs.LinkExists

/-!
# The hat homology of a link on every diagram

The hat knot Floer homology of a link is read on some diagram of the knot that the link becomes in a
connected sum of copies of `S² × S¹`.  Over the integers every diagram gives the groups of the grid
diagrams of the link.  The complexes are free of finite rank, so over every ring, too, a graded part
of a diagram with these groups gives the hat knot Floer homology of the link.

## Main results

* `FurtherNotions.KnotFloer.holdsForGenericPath_isLinkHatHomology_iff`: the homology on a graded part.
-/

open Set Finsupp HeegaardFloer FloerAnalysis FarFloer.Signs FurtherNotions.LinkKnotFloer
open ComparisonTheorems.HatHomology (GradedPart hatGroup holdsForGenericPath_nonempty_hatGroup)
open FarFloer.Based (hatSigned hasHatSquareZero)
open FurtherNotions.SignedKnotFloer (IsComplex nonempty_supportedHomology_linearEquiv)
open scoped Manifold ContDiff

noncomputable section

/-- The disks off the basepoints and the marks make the generators of one level a complex. -/
theorem ComparisonTheorems.HatHomology.GradedPart.isComplex_blockedDifferential {D : PointedDiagram}
    {z : Finset D.Surface} (N : GradedPart (toBasedDiagram D) z)
    (hz : ∀ p ∈ z, p ∉ (⋃ i, range (D.lower i)) ∪ ⋃ j, range (D.upper j)) {A : AnalyticData D}
    (o : CoherentOrientation {J | A.IsPath J} (torus (range ∘ D.lower)) (torus (range ∘ D.upper)))
    {J : EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}
    (hJ : A.IsPath J) (hsq : hatSigned (A := toBasedData A) o J ∘ₗ
      hatSigned (A := toBasedData A) o J = 0) (i : ℤ) :
    IsComplex (blockedDifferential z o J)
      (fun m => supported ℤ ℤ {x | x ∈ N.gens ∧ N.maslov x = m ∧ N.alexander x = i}) 1 := by
  obtain ⟨hmem, hsq⟩ := N.isComplex_levels hz (A := toBasedData A) hJ hsq
    (ordConnected_singleton (a := i))
  have key := fun m => congrArg (supported ℤ ℤ) (N.image_levels_singleton i m)
  simp only [← lmapDomain_supported] at key
  refine ⟨fun m m' hm v hv => ?_, fun m v hv => ?_⟩
  · rw [← key] at hv ⊢
    obtain ⟨v, hv, rfl⟩ := hv
    exact ⟨_, hmem m m' hm v hv, (N.blockedDifferential_lmapDomain hz o hJ i v).symm⟩
  · rw [← key] at hv
    obtain ⟨v, hv, rfl⟩ := hv
    rw [N.blockedDifferential_lmapDomain hz o hJ, N.blockedDifferential_lmapDomain hz o hJ,
      hsq m v hv, map_zero]

namespace FurtherNotions.KnotFloer

variable {m n : ℕ} {L : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (m + 1)}
  {Y : Type} [TopologicalSpace Y] [T2Space Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {o : Manifold.Orientation (𝓡 3) Y} {D : AnalyticDiagram o} {z : D.Surface}

/-- **The homology on a graded part.**  If the generators of a graded part have the groups of a grid
diagram of the link over the integers, then they give its hat knot Floer homology over every
ring. -/
theorem holdsForGenericPath_isLinkHatHomology_iff (R : Type) [CommRing R]
    {G : _root_.Grid.Diagram n} (hG : G.Presents L) (S : _root_.Grid.SignAssignment n)
    (u : {u : G.Component → Fin n // ∀ c, G.comp (u c) = c}) (hd : 0 < D.genus + 1 - 1)
    (hA : D.IsAdmissible) (hz : z ∈ offCurves (range ∘ D.lower) (range ∘ D.upper))
    (or : D.Orientations) (N : GradedPart (toBasedDiagram (AnalyticBridge.pointed D hd)) {z}) :
    D.HoldsForGenericPath fun J =>
      (∀ e i : ℤ, Nonempty (N.group (A := toBasedData (AnalyticBridge.data D hd)) or J {i} e ≃ₗ[ℤ]
        hatGroup G S u (e, i))) →
      ∀ H : ℚ → ℤ → ModuleCat.{0} R, IsLinkHatHomology R L H ↔ ∀ q i,
        Nonempty (H q i ≃ₗ[R] supportedHomology (bothDifferential R or J z)
          {x | x ∈ N.gens ∧ (N.maslov x + m / 2 : ℚ) = q ∧ N.alexander x = i}
          {x | x ∈ N.gens ∧ (N.maslov x + m / 2 : ℚ) = q + 1 ∧ N.alexander x = i}) := by
  have hDa := AnalyticBridge.isAdmissible_pointed D hd hA
  refine AnalyticDiagram.holdsForGenericPath_mono (AnalyticBridge.holdsForGenericPath_of_data D hd
    (hasHatSquareZero (D := toBasedDiagram (AnalyticBridge.pointed D hd)) hDa
      (toBasedData (AnalyticBridge.data D hd))).and_isPath) fun J ⟨hsq, hJ⟩ hN => ?_
  suffices key : ∀ H : ℚ → ℤ → ModuleCat.{0} R, IsLinkHatHomology R L H → ∀ q i,
      Nonempty (H q i ≃ₗ[R] supportedHomology (bothDifferential R or J z)
        {x | x ∈ N.gens ∧ (N.maslov x + m / 2 : ℚ) = q ∧ N.alexander x = i}
        {x | x ∈ N.gens ∧ (N.maslov x + m / 2 : ℚ) = q + 1 ∧ N.alexander x = i}) by
    refine fun H => ⟨key H, fun h => ?_⟩
    obtain ⟨H₀, h₀⟩ := exists_isLinkHatHomology R L
    have f := fun q i => (h q i).some.trans (key H₀ h₀ q i).some.symm
    obtain ⟨⟨Y', _, _, _, _, o', K, hK, D', z', or', hA', hD', hJ'⟩, hH⟩ := h₀
    exact ⟨⟨Y', _, _, _, _, o', K, hK, D', z', or', hA', hD',
      AnalyticDiagram.holdsForGenericPath_mono hJ' fun J' ⟨hf, M, A, hMA, g⟩ =>
        ⟨hf, M, A, hMA, fun e i => ⟨(f _ i).trans (g e i).some⟩⟩⟩,
      fun q i hq => (f q i).toEquiv.subsingleton_congr.2 (hH q i hq)⟩
  rintro H ⟨⟨_, _, _, _, _, o', K, hK, D', z', or', hA', hD', hJ'⟩, hH⟩ q i
  by_cases hq : ∃ e : ℤ, q = e + m / 2
  · obtain ⟨e, rfl⟩ := hq
    obtain ⟨J', ⟨hf, M, A, hMA, f⟩, hJ', hsq'⟩ := AnalyticBridge.exists_of_holdsForGenericPath
      (AnalyticDiagram.holdsForGenericPath_and hJ' (AnalyticDiagram.holdsForGenericPath_and
        (holdsForGenericPath_nonempty_hatGroup hG S u hK hA' hD' or')
        (holdsForGenericPath_differential_comp_self hA' (notMem_of_isKnotDiagram hD'))))
    have : Finite D.Generator := AnalyticBridge.finite_generator D
    have : Finite D'.Generator := AnalyticBridge.finite_generator D'
    have hz' : ∀ p ∈ ({z} : Finset D.Surface), p ∈ offCurves (range ∘ D.lower) (range ∘ D.upper) :=
      fun p hp => Finset.mem_singleton.1 hp ▸ hz
    -- the two complexes over the integers have the same homology
    have g := nonempty_supportedHomology_linearEquiv (R := R) (e := (1 : ℤ))
      (T := fun e => {x | M x = e ∧ A x = i}) (d := bothDifferential ℤ or' J' z')
      (δ := bothDifferential R or' J' z') (δ' := bothDifferential R or J z)
      (fun _ => Set.toFinite _) (fun _ => Set.toFinite _)
      ⟨fun k l hk v hv => bothDifferential_mem_supported hMA.1 l i v (hk ▸ hv),
        fun _ v _ => LinearMap.congr_fun (hsq' M A hMA.1 or' ℤ) v⟩
      (N.isComplex_blockedDifferential hz' (A := AnalyticBridge.data D hd) or hJ (hsq or) i)
      (fun x y => by
        rw [bothDifferential_single_apply, bothDifferential_single_apply, Int.cast_id, eq_intCast])
      (fun x y => (differential_single_apply D hd or J R x y).trans (eq_intCast _ _).symm)
      (fun e => ⟨(hJ' hf M A hMA e i).some.trans ((hN e i).some.symm.trans
        (N.nonempty_group_singleton hz' (A := AnalyticBridge.data D hd) or hJ i e).some)⟩) e
    have hs : ∀ k : ℤ, ∀ q : ℚ, q = k + m / 2 →
        {x | x ∈ N.gens ∧ (N.maslov x + m / 2 : ℚ) = q ∧ N.alexander x = i} =
          {x | x ∈ N.gens ∧ N.maslov x = k ∧ N.alexander x = i} := fun k q hk => by
      simp only [hk, add_left_inj, Int.cast_inj]
    rw [hs e _ rfl, hs (e + 1) _ (by push_cast; ring)]
    exact ⟨(f e i).some.trans g.some⟩
  · have := hH q i fun e he => hq ⟨e, he⟩
    have h0 : {x | x ∈ N.gens ∧ (N.maslov x + m / 2 : ℚ) = q ∧ N.alexander x = i} = ∅ :=
      eq_empty_of_forall_notMem fun x hx => hq ⟨_, hx.2.1.symm⟩
    have : Subsingleton (supportedHomology (bothDifferential R or J z)
        {x | x ∈ N.gens ∧ (N.maslov x + m / 2 : ℚ) = q ∧ N.alexander x = i}
        {x | x ∈ N.gens ∧ (N.maslov x + m / 2 : ℚ) = q + 1 ∧ N.alexander x = i}) :=
      subsingleton_cyclesModBoundaries fun c hc _ => ⟨0, zero_mem _, by
        rw [h0, supported_empty, Submodule.mem_bot] at hc
        rw [hc, map_zero]⟩
    exact ⟨.ofSubsingleton _ _⟩

end FurtherNotions.KnotFloer

end
