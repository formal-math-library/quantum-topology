/-
Lemmas only: systems of orientations with triangles along a move of the lower circles.
-/
import Canon.Lemmas.FloerTheory.Invariance.Dual.Proofs.LowerMoves
import Canon.Lemmas.FloerTheory.TriangleSystems.Existence
import Canon.Lemmas.HeegaardFloer.Conjugation.Diagram
import Canon.Lemmas.FurtherProofs.ContactClass.Integral.Proofs.TripleSystems

/-!
# Systems for the triangles of a move of the lower circles

In a triple whose first family replaces the middle one as the lower circles of a diagram, systems
of the three pairs carry one for all tamed triangles in the order `1`, `2`, `0`.  The first one is
given on the paths of the data, the middle one is arbitrary, and a given crossing of the first two
families has degree zero.  Twisted by any homomorphism of maps to the circle, the systems of the
outer pairs still carry one with the same first system.

## Main definitions

* `FurtherProofs.ContactClass.HasTurnedTriangles`: systems with a system for all tamed triangles.

## Main results

* `FurtherProofs.ContactClass.joined_corners_first`: joined last corners join the other two.
* `FurtherProofs.ContactClass.exists_hasTurnedTriangles`: the first systems.
* `FurtherProofs.ContactClass.HasTurnedTriangles.exists_triangleOrientation`: systems for data.
* `FurtherProofs.ContactClass.HasTurnedTriangles.exists_twist`: their twists.
-/

open Set Filter Topology Manifold3 HeegaardFloer HeegaardFloer.CurveFamily FloerAnalysis
  FloerAnalysis.Degeneration FloerAnalysis.Orientation FloerAnalysis.Isotopy FloerTheory
  FloerTheory.Differences
open FarFloer.ContactIndependence (TriangleOrientation triangleFamilies)
open FarFloer.Signs (IsTamedTriangleFamily offTriple offTriple_subset restrictPaths restrictTriangle
  twistTriangle)
open scoped Manifold ContDiff ENNReal

noncomputable section

namespace FurtherProofs.ContactClass

section Corners

open FarFloer.Signs

/-- **Joined corners, the first two families.**  If the curves of the first family are combinations
of those of the middle one and the generators of these two families are joined, triangles whose last
corners are joined have joined first and middle corners. -/
theorem joined_corners_first {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S]
    [Nonempty S] {d : ℕ} {a b c : Fin d → Circle → S} {g : ℕ} (hS : Surface.IsOfType S g 0 0)
    (hd : 2 ≤ d ∨ (d = 1 ∧ g ≤ 1)) (ha : IsCurveFamily a) (hb : IsCurveFamily b)
    (hspan : ∀ i, ∃ m : Fin d → ℤ, ∀ u : C(S, Circle),
      Circle.degree (u.comp ⟨a i, ha.continuous i⟩) =
        ∑ k, m k * Circle.degree (u.comp ⟨b k, hb.continuous k⟩))
    (hjoined : ∀ y y' : ↥(torus (range ∘ a) ∩ torus (range ∘ b)),
      Nonempty (WhitneyClass (torus (range ∘ a)) (torus (range ∘ b))
        (y : SymmetricProductSpace S d) y'))
    ⦃x x' : ↥(torus (range ∘ a) ∩ torus (range ∘ b))⦄
    ⦃y y' : ↥(torus (range ∘ b) ∩ torus (range ∘ c))⦄
    ⦃v v' : ↥(torus (range ∘ a) ∩ torus (range ∘ c))⦄
    (ψ : TriangleClass (torus (range ∘ a)) (torus (range ∘ b)) (torus (range ∘ c))
      (x : SymmetricProductSpace S d) y v)
    (ψ' : TriangleClass (torus (range ∘ a)) (torus (range ∘ b)) (torus (range ∘ c))
      (x' : SymmetricProductSpace S d) y' v')
    (hv : Nonempty (WhitneyClass (torus (range ∘ a)) (torus (range ∘ c))
      (v : SymmetricProductSpace S d) v')) :
    Nonempty (WhitneyClass (torus (range ∘ a)) (torus (range ∘ b))
      (x : SymmetricProductSpace S d) x') ∧
    Nonempty (WhitneyClass (torus (range ∘ b)) (torus (range ∘ c))
      (y : SymmetricProductSpace S d) y') := by
  refine ⟨hjoined x x', Nonempty.map Duality.classEquiv ?_⟩
  obtain ⟨φ⟩ := hv
  obtain ⟨φ'⟩ := hjoined x x'
  obtain ⟨⟨u, hu⟩, rfl⟩ := Quot.exists_rep φ
  obtain ⟨⟨u', hu'⟩, rfl⟩ := Quot.exists_rep φ'
  obtain ⟨⟨t, ht⟩, rfl⟩ := Quot.exists_rep ψ
  obtain ⟨⟨t', ht'⟩, rfl⟩ := Quot.exists_rep ψ'
  obtain ⟨A, C, hA, hC, hAC⟩ := exists_paths_of_disc hu
  obtain ⟨F, E, hF, hE, hFE⟩ := exists_paths_of_disc hu'
  obtain ⟨A₁, B₁, C₁, hA₁, hB₁, hC₁, h₁⟩ := exists_paths_of_triangle ht
  obtain ⟨A₂, B₂, C₂, hA₂, hB₂, hC₂, h₂⟩ := exists_paths_of_triangle ht'
  refine nonempty_whitneyClass_of_turns hS hd hb ha hspan x'.2.2 ((C₂.trans C.symm).trans C₁.symm)
    (mem_trans (mem_trans hC₂ (mem_symm hC)) (mem_symm hC₁)) B₂.symm (mem_symm hB₂)
    (E.symm.trans B₁) (mem_trans (mem_symm hE) hB₁) (((A₂.trans A.symm).trans A₁.symm).trans F)
    (mem_trans (mem_trans (mem_trans hA₂ (mem_symm hA)) (mem_symm hA₁)) hF) fun w => ?_
  have e₁ := Circle.displacement_homotopic (ClassExistence.productMap w) h₁
  have e₂ := Circle.displacement_homotopic (ClassExistence.productMap w) h₂
  have e₃ := Circle.displacement_homotopic (ClassExistence.productMap w) hAC
  have e₄ := Circle.displacement_homotopic (ClassExistence.productMap w) hFE
  simp only [Circle.displacement_trans, Circle.displacement_symm] at e₁ e₂ ⊢
  linarith

end Corners

section Degree

variable {d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] {𝒥ab 𝒥bc 𝒥ac : Set (EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X)}
  {Ta Tb Tc : Set X} {oab : CoherentOrientation 𝒥ab Ta Tb} {obc : CoherentOrientation 𝒥bc Tb Tc}
  {oac : CoherentOrientation 𝒥ac Ta Tc} {Jab Jbc Jac : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X}
  {𝒦 : Set (EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) X)}

/-- Where the index is a change of a parity a system has a partner in which a given first corner
has degree zero. -/
theorem nonempty_triangleOrientation_singleton {g : ↥(Tb ∩ Tc) → ℤˣ}
    (hg : TriangleSystems.IsIndexParity Tb Tc Jbc g) (x : ↥(Ta ∩ Tb))
    (τ : TriangleOrientation oab obc oac Jab Jbc Jac 𝒦 ∅) :
    Nonempty (TriangleOrientation oab obc oac Jab Jbc Jac 𝒦 {x}) := by
  obtain ⟨a, ha⟩ := τ.exists_isTriangleDegree
  have h := TriangleSystems.isTriangleDegree_add ha hg (δ := fun _ => a x) fun _ _ _ _ _ _ _ => rfl
  refine ⟨.ofDegree _ h fun y hy => ?_⟩
  obtain rfl := mem_singleton_iff.1 hy
  exact CharTwo.add_self_eq_zero (a y) ▸ h.corner y

end Degree

variable {D : MultiDiagram 3} {θ : D.Generator 1 2}

/-- Three systems of orientations carry, in the order `1`, `2`, `0`, a system for all tamed
triangles in which the degree of `θ` is zero. -/
def HasTurnedTriangles (θ : D.Generator 1 2) (oab : TamedOrientations (D.pair 1 2 (by decide)))
    (obc : TamedOrientations (D.pair 2 0 (by decide)))
    (oac : TamedOrientations (D.pair 1 0 (by decide))) : Prop :=
  ∀ Jab Jbc Jac, IsTamedPath (torus (range ∘ D.curve 1)) (torus (range ∘ D.curve 2)) Jab →
    IsTamedPath (torus (range ∘ D.curve 2)) (torus (range ∘ D.curve 0)) Jbc →
    IsTamedPath (torus (range ∘ D.curve 1)) (torus (range ∘ D.curve 0)) Jac →
    Nonempty (TriangleOrientation oab obc oac Jab Jbc Jac
      {K | IsTamedTriangleFamily (torus (range ∘ D.curve 1)) (torus (range ∘ D.curve 2))
        (torus (range ∘ D.curve 0)) K} {θ})

/-- **The systems of a move of the lower circles**, the middle one given, and the first one on the
paths of data. -/
theorem exists_hasTurnedTriangles [Fact (1 ≤ (3 : ℝ≥0∞))] (hk : D.k = 1) {Δ : MultiAnalyticData D}
    (θ : D.Generator 1 2)
    (hspan : ∀ i, ∃ n : Fin D.d → ℤ, ∀ u : C(D.Surface, Circle),
      Circle.degree
          (u.comp ⟨D.curve 1 i, (D.curve_isSmoothEmbedding 1 i).isEmbedding.continuous⟩) =
        ∑ k, n k * Circle.degree
          (u.comp ⟨D.curve 2 k, (D.curve_isSmoothEmbedding 2 k).isEmbedding.continuous⟩))
    (hjoined : ∀ y y' : D.Generator 1 2, Nonempty (WhitneyClass (torus (range ∘ D.curve 1))
      (torus (range ∘ D.curve 2)) y.1 y'.1))
    (oab : CoherentOrientation {P : D.PathOn | (Δ.pairData 1 2 (by decide)).IsPath P}
      (torus (range ∘ D.curve 1)) (torus (range ∘ D.curve 2)))
    (obc : TamedOrientations (D.pair 2 0 (by decide))) :
    ∃ (oab₀ : TamedOrientations (D.pair 1 2 (by decide)))
      (oac : TamedOrientations (D.pair 1 0 (by decide))), HasTurnedTriangles θ oab₀ obc oac ∧
      ∀ P, (Δ.pairData 1 2 (by decide)).IsPath P → ∀ ⦃x y : D.Generator 1 2⦄
        (φ : Cls (D.curve 1) (D.curve 2) x y) (O), oab₀.diskSign P φ O = oab.diskSign P φ O := by
  have := NeZero.mk D.d_pos.ne'
  have : Subsingleton (Fin D.k) := Fin.subsingleton_iff_le_one.2 hk.le
  have hs : ∀ a k, ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ∞ fun t : ℝ => D.curve a k (Circle.exp t) :=
    fun a k => (D.curve_isSmoothEmbedding a k).contMDiff.comp contMDiff_circleExp
  have hd : 2 ≤ D.d ∨ (D.d = 1 ∧ D.genus ≤ 1) := by
    have := D.d_add_one
    have := D.d_pos
    omega
  obtain ⟨õ, hõ⟩ := exists_tamedExtension (A := Δ.pairData 1 2 (by decide)) oab
  obtain ⟨Oab, Obc, Oac, hO⟩ := TriangleSystems.exists_systems D.d_pos (D.isCurveFamily_curve 1)
    (D.isCurveFamily_curve 2) (D.isCurveFamily_curve 0) (D.transverse 1 2 (by decide))
    (D.transverse 2 0 (by decide)) (D.transverse 1 0 (by decide)) (hs 1) (hs 2) (hs 0)
    (D.no_triple_point 1 2 0 (by decide) (by decide) (by decide))
  obtain ⟨oab₀, obc₀, oac, h₁, h₂, h⟩ := FarFloer.Signs.exists_system_forall_of_blocks
    (D.isCurveFamily_curve 1) (D.isCurveFamily_curve 2) (D.isCurveFamily_curve 0)
    (D.transverse 1 2 (by decide)) (D.transverse 2 0 (by decide)) (D.transverse 1 0 (by decide))
    (hs 1) (hs 2) (hs 0) (p := D.w)
    (fun i => ⟨fun h => h.elim (D.w_notMem i 1) (D.w_notMem i 2),
      fun h => h.elim (D.w_notMem i 2) (D.w_notMem i 0)⟩)
    (joined_corners_first D.isOfType hd (D.isCurveFamily_curve 1) (D.isCurveFamily_curve 2) hspan
      hjoined)
    (fun _ h => h) (fun _ h₀ _ h₁ => FarFloer.Signs.exists_joiningPath_of_tamed h₀ h₁)
    (isTamedPath_complexPath (D.pair 1 2 (by decide))) (fun _ _ _ => rfl)
    (fun _ h => h) (fun _ h₀ _ h₁ => FarFloer.Signs.exists_joiningPath_of_tamed h₀ h₁)
    (isTamedPath_complexPath (D.pair 2 0 (by decide))) (fun _ _ _ => rfl)
    (fun z hz => (D.component 2 z hz).exists) (o₀ab := Oab) (o₀bc := Obc) Oac õ obc
  have h₁' : ∀ ⦃x y : D.Generator 1 2⦄ (φ : Cls (D.curve 1) (D.curve 2) x y),
      HasSignRatio õ oab₀ φ 1 := fun x y φ =>
    (exists_isDomain φ).elim fun F hF =>
      h₁ φ F hF fun i j => congrArg (fun k => F (D.w k)) (Subsingleton.elim i j)
  have h₂' : ∀ ⦃x y : D.Generator 2 0⦄ (φ : Cls (D.curve 2) (D.curve 0) x y),
      HasSignRatio obc obc₀ φ 1 := fun x y φ =>
    (exists_isDomain φ).elim fun F hF =>
      h₂ φ F hF fun i j => congrArg (fun k => F (D.w k)) (Subsingleton.elim i j)
  refine ⟨oab₀, oac, fun Jab Jbc Jac ha hb _ => ?_, fun P hP x y φ O => ?_⟩
  · obtain ⟨⟨τ₀⟩, hpar⟩ := hO Jab Jbc Jac ha
    obtain ⟨τ⟩ := h _ _ _ _ _ τ₀
    obtain ⟨g, hg⟩ := hpar hb
    exact nonempty_triangleOrientation_singleton hg θ (twistTriangle τ (fun _ _ _ _ => 1)
      (χab := fun _ _ _ => 1) (χbc := fun _ _ _ => 1) (χac := fun _ _ _ => 1)
      (fun _ _ φ J r hJ hr b hb => by simp)
      (fun _ _ φ J r hJ hr b hb => by simpa using (h₂' φ J r hJ hr b hb).symm)
      (fun _ _ φ J r hJ hr b hb => by simp) (by simp) (by simp) (by simp))
  · rw [FarFloer.Signs.diskSign_eq_mul_of_hasSignRatio (h₁' φ) P O, Units.val_one, one_mul]
    exact FarFloer.Signs.diskSign_eq_of_sign_eq (o := oab) (o' := õ) hP
      (FarFloer.Signs.isTamedPath_of_isPath hP) (fun r b hr hb => hõ φ P r b hP hr hb) O

/-- **Systems for data.** -/
theorem HasTurnedTriangles.exists_triangleOrientation {Δ : MultiAnalyticData D}
    {oab : TamedOrientations (D.pair 1 2 (by decide))}
    {obc : TamedOrientations (D.pair 2 0 (by decide))}
    {oac : TamedOrientations (D.pair 1 0 (by decide))} (h : HasTurnedTriangles θ oab obc oac)
    {o : CoherentOrientation {J : D.PathOn | (Δ.pairData 1 2 (by decide)).IsPath J}
      (torus (range ∘ D.curve 1)) (torus (range ∘ D.curve 2))}
    {p : CoherentOrientation {J : D.PathOn | (Δ.pairData 2 0 (by decide)).IsPath J}
      (torus (range ∘ D.curve 2)) (torus (range ∘ D.curve 0))}
    {q : CoherentOrientation {J : D.PathOn | (Δ.pairData 1 0 (by decide)).IsPath J}
      (torus (range ∘ D.curve 1)) (torus (range ∘ D.curve 0))}
    (ho : IsTamedExtension (Δ.pairData 1 2 (by decide)) oab o)
    (hp : IsTamedExtension (Δ.pairData 2 0 (by decide)) obc p)
    (hq : IsTamedExtension (Δ.pairData 1 0 (by decide)) oac q)
    {Jab Jbc Jac : D.PathOn} (ha : (Δ.pairData 1 2 (by decide)).IsPath Jab)
    (hb : (Δ.pairData 2 0 (by decide)).IsPath Jbc) (hc : (Δ.pairData 1 0 (by decide)).IsPath Jac) :
    Nonempty (TriangleOrientation o p q Jab Jbc Jac (triangleFamilies (range ∘ D.curve 1)
      (range ∘ D.curve 2) (range ∘ D.curve 0) Δ.marked Δ.nearDiagonal Δ.metric Jab Jbc Jac)
      {θ}) := by
  have t₁ := fun P (h : (Δ.pairData 1 2 (by decide)).IsPath P) =>
    FarFloer.Signs.isTamedPath_of_isPath h
  have t₂ := fun P (h : (Δ.pairData 2 0 (by decide)).IsPath P) =>
    FarFloer.Signs.isTamedPath_of_isPath h
  have t₃ := fun P (h : (Δ.pairData 1 0 (by decide)).IsPath P) =>
    FarFloer.Signs.isTamedPath_of_isPath h
  obtain ⟨τ⟩ := h _ _ _ (t₁ _ ha) (t₂ _ hb) (t₃ _ hc)
  have hs : ∀ a k, ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ∞ fun t : ℝ => D.curve a k (Circle.exp t) :=
    fun a k => (D.curve_isSmoothEmbedding a k).contMDiff.comp contMDiff_circleExp
  exact ⟨(twistTriangle (oab' := o) (obc' := p) (oac' := q) (restrictTriangle τ t₁ t₂ t₃)
    (fun _ _ _ _ => 1) (χab := fun _ _ _ => 1) (χbc := fun _ _ _ => 1) (χac := fun _ _ _ => 1)
    (fun _ _ φ J r hJ hr b hb => by simp [← ho φ J r b hJ hr hb, restrictPaths])
    (fun _ _ φ J r hJ hr b hb => by simp [← hp φ J r b hJ hr hb, restrictPaths])
    (fun _ _ φ J r hJ hr b hb => by simp [← hq φ J r b hJ hr hb, restrictPaths])
    (by simp) (by simp) (by simp)).restrict (fun K ⟨_, hK⟩ =>
      FarFloer.Signs.isTamedTriangleFamily_of_isTriangleFamily (D.isCurveFamily_curve 1)
        (D.isCurveFamily_curve 2) (D.isCurveFamily_curve 0) (hs 1) (hs 2) (hs 0) hK)
    (TriangleOrientation.degree_eq_zero _)⟩

variable {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]

/-- **Twists of the outer systems** carry triangles with the same first system. -/
theorem HasTurnedTriangles.exists_twist (o : Manifold.Orientation (𝓡 3) M) (hk : D.k = 1)
    {H₁ H₂ : Set M} {ι : D.Surface → M} (hι : Topology.IsEmbedding ι) (hrange : range ι = H₁ ∩ H₂)
    {g : ℕ} (e : g + D.k - 1 = D.d) {w : Fin D.k → M}
    (hD : IsPointedHeegaardDiagram g D.k H₁ H₂ (fun i => ι ∘ D.curve 2 (Fin.cast e i))
      (fun i => ι ∘ D.curve 0 (Fin.cast e i)) w)
    {oab : TamedOrientations (D.pair 1 2 (by decide))}
    {obc : TamedOrientations (D.pair 2 0 (by decide))}
    {oac : TamedOrientations (D.pair 1 0 (by decide))} (h : HasTurnedTriangles θ oab obc oac)
    (S : Set (D.Generator 2 0)) (S' : Set (D.Generator 1 0)) (δ : C(M, Circle) →* ℤˣ) :
    ∃ (obc' : TamedOrientations (D.pair 2 0 (by decide)))
      (oac' : TamedOrientations (D.pair 1 0 (by decide))),
      HasTamedDifference ⟨D.pair 2 0 (by decide), H₁, H₂, ι, S⟩ obc obc' δ ∧
      HasTamedDifference ⟨D.pair 1 0 (by decide), H₁, H₂, ι, S'⟩ oac oac' δ ∧
      HasTurnedTriangles θ oab obc' oac' := by
  have hcl : ∀ a i, IsClosed (range (D.curve a i)) := fun a i =>
    (isCompact_range (D.curve_isSmoothEmbedding a i).isEmbedding.continuous).isClosed
  have := hι.t2Space
  have := D.isOfType.compactSpace
  obtain ⟨G, hG, hG1, hG20, hG10, hG21⟩ := exists_tripleSign_of_eq (a := D.curve 0)
    (b := D.curve 2) (c := D.curve 1) o hk e hι (hrange.trans (inter_comm _ _))
    (HeegaardFloer.Conjugation.isPointedHeegaardDiagram_exchange hD) (hcl 0) (hcl 2) (hcl 1)
    (FloerAnalysis.finite_curves_inter (D.isCurveFamily_curve 0) (D.isCurveFamily_curve 1)
      (D.transverse 0 1 (by decide))) δ
  -- the sign read in the order of the triangles
  have hU : offTriple (range ∘ D.curve 0) (range ∘ D.curve 2) (range ∘ D.curve 1) ⊆
      offTriple (range ∘ D.curve 1) (range ∘ D.curve 2) (range ∘ D.curve 0) := fun p hp => by
    rw [mem_offTriple_iff] at hp ⊢
    tauto
  let G' : (↥(offTriple (range ∘ D.curve 1) (range ∘ D.curve 2) (range ∘ D.curve 0)) → ℤ) → ℤˣ :=
    fun f => G fun p => f ⟨p, hU p.2⟩
  have hG' : ∀ f h, G' (f + h) = G' f * G' h := fun f h => hG _ _
  have hG1' : ∀ n : ℤ, G' (fun _ => n) = 1 := hG1
  obtain ⟨-, hbc, hac⟩ := offTriple_subset (a := range ∘ D.curve 1) (b := range ∘ D.curve 2)
    (c := range ∘ D.curve 0)
  obtain ⟨obc', hobc⟩ := exists_twistedSystem (D.isCurveFamily_curve 2) (D.isCurveFamily_curve 0)
    (D.transverse 2 0 (by decide)) hbc G' hG' hG1' obc
  obtain ⟨oac', hoac⟩ := exists_twistedSystem (D.isCurveFamily_curve 1) (D.isCurveFamily_curve 0)
    (D.transverse 1 0 (by decide)) hac G' hG' hG1' oac
  have hdual : ∀ (a : Fin D.d → Circle → D.Surface), (∀ (P : M → ℤ) (η : C(M, Circle)),
      HasChernPairing.IsDual H₂ H₁ (fun i => ι ∘ D.curve 0 i) (fun i => ι ∘ a i) P
        (fun y => (η y : ℂ)) → G (fun p => P (ι p)) = δ η) →
      ∀ (P : M → ℤ) (η : C(M, Circle)), HasChernPairing.IsDual H₁ H₂ (fun i => ι ∘ a i)
        (fun i => ι ∘ D.curve 0 i) P (fun y => (η y : ℂ)) → G (fun p => P (ι p)) = δ η := by
    intro a ha P η hη
    rw [ha P η⁻¹ (isDual_swap hη), map_inv, Int.units_inv_eq_self]
  refine ⟨obc', oac', hasTamedDifference_of_sign (P := ⟨D.pair 2 0 (by decide), H₁, H₂, ι, S⟩) hbc
    G' (hdual _ hG20) hobc, hasTamedDifference_of_sign
      (P := ⟨D.pair 1 0 (by decide), H₁, H₂, ι, S'⟩) hac G' (hdual _ hG10) hoac,
    fun Jab Jbc Jac ha hb hc => ?_⟩
  obtain ⟨τ⟩ := h Jab Jbc Jac ha hb hc
  refine nonempty_triangleOrientation_of_hasSignRatio G' hG' (fun x y φ F hF J r _ _ β _ => ?_)
    hobc hoac τ
  have hF' : IsDomain (range ∘ D.curve 2) (range ∘ D.curve 1) (Duality.classEquiv φ) F :=
    fun p hp n => (Duality.hasClassMultiplicity_classEquiv_iff φ n).trans
      (hF p (by rwa [offCurves, union_comm] at hp) n)
  have h1 : G' (fun p => F p) = 1 := hG21 (x := ⟨y.1, y.2.2, y.2.1⟩) (y := ⟨x.1, x.2.2, x.2.1⟩)
    _ F hF'
  rw [h1, Units.val_one, one_mul]

end FurtherProofs.ContactClass

end
