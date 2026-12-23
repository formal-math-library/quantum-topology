/-
Classifying maps of families of connections over manifolds of dimension at most two.
-/
import Canon.Lemmas.ChernSimons.ClassicalLine
import Canon.Lemmas.FurtherTheory.ChernSimons.CurveVanishing
import Canon.Lemmas.Gauge.CylinderValue

/-!
# Classifying maps of families of connections

A smooth family of connections on a bundle over a manifold of dimension at most two, possibly with
boundary, is one connection on the product with the parameters, so with at most two parameters it
has a classifying map, and with one parameter two such maps are homotopic. Along the homotopy the
Chern–Weil form vanishes, and so does the Chern–Simons form on lifts of curves.

## Main definitions and results

* `FurtherTheory.isSmoothForm_pullback_chernSimonsForm`: Chern–Simons forms are smooth on
  manifolds without boundary.
* `FurtherTheory.IsFamilyMap`: classifying maps of families.
* `FurtherTheory.exists_familyMap`: their existence.
* `FurtherTheory.exists_familyHomotopy`: homotopies between them.
-/

open Bundle MulOpposite Manifold ChernSimons PrincipalBundle
open scoped Manifold ContDiff

set_option maxSynthPendingDepth 3

noncomputable section

namespace FurtherTheory

section SmoothForm

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  {EM : Type} [NormedAddCommGroup EM] [NormedSpace ℝ EM] {HM : Type} [TopologicalSpace HM]
  {IM : ModelWithCorners ℝ EM HM} {M : Type} [TopologicalSpace M] [ChartedSpace HM M]
  {EX : Type} [NormedAddCommGroup EX] [NormedSpace ℝ EX] {HX : Type} [TopologicalSpace HX]
  {IX : ModelWithCorners ℝ EX HX} {X : Type} [TopologicalSpace X] [ChartedSpace HX X]
  [IsManifold IX ∞ X]
  {EP : Type} [NormedAddCommGroup EP] [NormedSpace ℝ EP] {HP : Type} [TopologicalSpace HP]
  {IP : ModelWithCorners ℝ EP HP} {P : PrincipalBundle.{0} G X} [ChartedSpace HP P.E]
  [IsManifold IP ∞ P.E]

/-- The pullback of a Chern–Simons three-form to a manifold without boundary is smooth. -/
theorem isSmoothForm_pullback_chernSimonsForm [IsManifold IM ∞ M] [FiniteDimensional ℝ EM]
    [IM.Boundaryless] {hP : P.IsSmooth IX I IP} (pol : LieGroup.invariantForms I G (1 + 1))
    (Θ : P.connections I IP hP) {s : M → P.E} (hs : ContMDiff IM IP ∞ s) :
    IsSmoothForm IM (Manifold.pullback IM IP s (P.chernSimonsForm I IP (k := 1) pol Θ)) := by
  have key : ∀ (η : (m : M) → TangentSpace IM m [⋀^Fin 3]→L[ℝ] ℝ)
      (W : (z : ℝ × M) → TangentSpace (𝓘(ℝ, ℝ).prod IM) z [⋀^Fin 4]→L[ℝ] ℝ),
      IsSmoothForm (𝓘(ℝ, ℝ).prod IM) W →
      (∀ m (v : Fin 3 → EM), (show EM [⋀^Fin 3]→L[ℝ] ℝ from η m) v = ∫ t in (0 : ℝ)..1,
        (show (ℝ × EM) [⋀^Fin 4]→L[ℝ] ℝ from W (t, m))
          (Matrix.vecCons ((1, 0) : ℝ × EM) fun i => (0, v i))) → IsSmoothForm IM η := by
    intro η W hW h
    have e : η = formIntegral (sliceContraction W) 0 1 := by
      funext x
      refine ContinuousAlternatingMap.ext fun v => (h x v).trans ?_
      exact (ContinuousAlternatingMap.apply ℝ EM ℝ v).intervalIntegral_comp_comm
        ((hW.sliceContraction.contDiff_eval x).continuous.intervalIntegrable 0 1)
    rw [e]
    exact (hW.sliceContraction.formIntegral 0).isSmoothForm 1
  refine key _ _ ((LieGroup.isSmoothForm_chernWeilForm_four pol
    (LieGroup.isSmoothForm_oneForm (contMDiff_diagonalSegment Θ))).pullback
      (f := fun q : ℝ × M => (q.1, (s q.2, (1 : G))))
      (contMDiff_fst.prodMk ((hs.comp contMDiff_snd).prodMk contMDiff_const))) fun m v => ?_
  exact pullback_chernSimonsForm_eq_integral pol Θ hs m
    (intervalIntegrable_diagonalSegment pol Θ (s m)) v

end SmoothForm

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  [IsTopologicalGroup G]
  {EG BG : Type} [TopologicalSpace EG] [TopologicalSpace BG] [MulAction G EG] {ξ : EG → BG}
  {lam : AlgebraicTopology.singularCohomologyB ℤ BG ℤ 4} (D : UniversalData I G ξ lam)
  {EY : Type} [NormedAddCommGroup EY] [NormedSpace ℝ EY]
  {HY : Type} [TopologicalSpace HY] {IY : ModelWithCorners ℝ EY HY}
  {Y : Type} [TopologicalSpace Y] [ChartedSpace HY Y]
  {EQ : Type} [NormedAddCommGroup EQ] [NormedSpace ℝ EQ] {HQ : Type} [TopologicalSpace HQ]
  {IQ : ModelWithCorners ℝ EQ HQ} {Q : PrincipalBundle.{0} G Y} [ChartedSpace HQ Q.E]
  {EX HX : Type} [NormedAddCommGroup EX] [NormedSpace ℝ EX] [TopologicalSpace HX]
  {X : Type} [TopologicalSpace X] [ChartedSpace HX X]
  {EX' HX' : Type} [NormedAddCommGroup EX'] [NormedSpace ℝ EX'] [TopologicalSpace HX']
  {IX' : ModelWithCorners ℝ EX' HX'} {X' : Type} [TopologicalSpace X'] [ChartedSpace HX' X']

/-- A classifying map of a family of connections: a map of `X × Q` that pulls the universal
connection back to the connections of the family, with no component along the parameters. -/
def IsFamilyMap (IX : ModelWithCorners ℝ EX HX)
    (A : X → ∀ q : Q.E, TangentSpace IQ q →L[ℝ] GroupLieAlgebra I G)
    (K : X × Q.E → D.bundle.E) : Prop :=
  ContMDiff (IX.prod IQ) D.IP ∞ K ∧ (∀ (g : G) x q, K (x, op g • q) = op g • K (x, q)) ∧
    ∀ z : X × Q.E, D.connection (K z) ∘L mfderiv (IX.prod IQ) D.IP K z =
      A z.1 z.2 ∘L mfderiv (IX.prod IQ) IQ Prod.snd z

variable {D} {IX : ModelWithCorners ℝ EX HX}
  {A : X → ∀ q : Q.E, TangentSpace IQ q →L[ℝ] GroupLieAlgebra I G} {K : X × Q.E → D.bundle.E}

/-- A change of the parameters gives a classifying map of the composite family. -/
theorem IsFamilyMap.reparam (hK : IsFamilyMap D IX A K) {r : X' → X} (hr : ContMDiff IX' IX ∞ r) :
    IsFamilyMap D IX' (fun x => A (r x)) fun z => K (r z.1, z.2) := by
  have hg : ContMDiff (IX'.prod IQ) (IX.prod IQ) ∞ fun w : X' × Q.E => (r w.1, w.2) :=
    (hr.comp contMDiff_fst).prodMk contMDiff_snd
  refine ⟨hK.1.comp hg, fun g x q => hK.2.1 g _ q, fun z => ?_⟩
  have e1 : mfderiv (IX'.prod IQ) D.IP (fun w : X' × Q.E => K (r w.1, w.2)) z =
      (mfderiv (IX.prod IQ) D.IP K (r z.1, z.2)).comp
        (mfderiv (IX'.prod IQ) (IX.prod IQ) (fun w : X' × Q.E => (r w.1, w.2)) z) :=
    mfderiv_comp z (hK.1.mdifferentiableAt (by simp)) (hg.mdifferentiableAt (by simp))
  have e2 : mfderiv (IX'.prod IQ) IQ Prod.snd z =
      (mfderiv (IX.prod IQ) IQ Prod.snd (r z.1, z.2)).comp
        (mfderiv (IX'.prod IQ) (IX.prod IQ) (fun w : X' × Q.E => (r w.1, w.2)) z) :=
    mfderiv_comp z (g := (Prod.snd : X × Q.E → Q.E)) mdifferentiableAt_snd
      (hg.mdifferentiableAt (by simp))
  rw [e1, e2, ← ContinuousLinearMap.comp_assoc, hK.2.2 (r z.1, z.2)]
  rfl

section Existence

variable [IsManifold IY ∞ Y] [IsManifold IQ ∞ Q.E] {hQ : Q.IsSmooth IY I IQ}
  [FiniteDimensional ℝ EY] [T2Space Y] [SecondCountableTopology Y] (hd : Module.finrank ℝ EY ≤ 2)

variable (D) in
include hd in
/-- **Smooth families with at most two parameters have classifying maps.** -/
theorem exists_familyMap {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] (hV : Module.finrank ℝ V ≤ 2) (A : V → Q.connections I IQ hQ)
    (hA : ContMDiff (𝓘(ℝ, V).prod IQ.tangent) 𝓘(ℝ, E) ∞
      fun z : V × TangentBundle IQ Q.E => @id E ((A z.1).1 z.2.1 z.2.2)) :
    ∃ (K : V × Q.E → D.bundle.E) (k : V × Y → D.B),
      IsFamilyMap D 𝓘(ℝ, V) (fun v => (A v).1) K ∧ ContMDiff (𝓘(ℝ, V).prod IY) D.IB ∞ k ∧
        ∀ v q, k (v, Q.proj q) = D.bundle.proj (K (v, q)) := by
  have : SecondCountableTopology V := secondCountable_of_proper
  let _ := Q.prodTotalChartedSpace (H' := HQ) (HX := V) V
  have := Q.isManifold_prodTotal IQ 𝓘(ℝ, V) V
  let C : ∀ z : (Q.prod V (Homeomorph.refl (V × Y))).E,
      TangentSpace (𝓘(ℝ, V).prod IQ) z →L[ℝ] GroupLieAlgebra I G :=
    fun z => (A (show V × Q.E from z).1).1 (show V × Q.E from z).2 ∘L
      mfderiv (𝓘(ℝ, V).prod IQ) IQ
        (fun q : (Q.prod V (Homeomorph.refl (V × Y))).E => (show V × Q.E from q).2) z
  have hC : (Q.prod V (Homeomorph.refl (V × Y))).IsConnection I (𝓘(ℝ, V).prod IQ)
      (hQ.prod 𝓘(ℝ, V) V) C := by
    refine ⟨?_, fun g p v => ?_, fun p v => ?_⟩
    · exact hA.comp (f := fun w : TangentBundle (𝓘(ℝ, V).prod IQ) (V × Q.E) =>
        (w.proj.1, tangentMap (𝓘(ℝ, V).prod IQ) IQ Prod.snd w))
        ((contMDiff_fst.comp (contMDiff_proj (TangentSpace (𝓘(ℝ, V).prod IQ)))).prodMk
          (contMDiff_snd.contMDiff_tangentMap le_rfl))
    · exact ((A (show V × Q.E from p).1).2.prod 𝓘(ℝ, V) V).equivariant g p v
    · exact ((A (show V × Q.E from p).1).2.prod 𝓘(ℝ, V) V).vertical p v
  obtain ⟨F, hF, hFg, hFA⟩ := D.exists_connectionMap (𝓘(ℝ, V).prod IY)
    (show Module.finrank ℝ (V × EY) ≤ 4 by rw [Module.finrank_prod]; omega) _
    (Q.prod V (Homeomorph.refl (V × Y))) (hQ.prod 𝓘(ℝ, V) V) _ hC
  obtain ⟨k, hk, hkK⟩ := hQ.exists_baseMap_prod D.isSmooth hF fun g v q => hFg g (v, q)
  exact ⟨F, k, ⟨hF, fun g v q => hFg g (v, q), hFA⟩, hk, hkK⟩

include hQ hd in
/-- **Homotopies of classifying maps.** Two classifying maps of a family with one parameter are
joined by a homotopy through such maps. The Chern–Weil form vanishes along its map of bases and
the Chern–Simons form along its restriction to families of curves. -/
theorem exists_familyHomotopy {A : ℝ → ∀ q : Q.E, TangentSpace IQ q →L[ℝ] GroupLieAlgebra I G}
    {K K' : ℝ × Q.E → D.bundle.E} (hK : IsFamilyMap D 𝓘(ℝ, ℝ) A K)
    (hK' : IsFamilyMap D 𝓘(ℝ, ℝ) A K') :
    ∃ (T : ℝ × (ℝ × Q.E) → D.bundle.E) (g : ℝ × (ℝ × Y) → D.B),
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓘(ℝ, ℝ).prod IQ)) D.IP ∞ T ∧
      (∀ t, PrincipalBundle.IsConnectionFamily 𝓘(ℝ, ℝ) D.connection (A t)
        fun z : ℝ × Q.E => T (z.1, (t, z.2))) ∧
      (∀ z, T (0, z) = K z) ∧ (∀ z, T (1, z) = K' z) ∧
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓘(ℝ, ℝ).prod IY)) D.IB ∞ g ∧
      (∀ s t q, g (s, (t, Q.proj q)) = D.bundle.proj (T (s, (t, q)))) ∧
      pullback (𝓘(ℝ, ℝ).prod (𝓘(ℝ, ℝ).prod IY)) D.IB g D.chernWeilForm = 0 ∧
      ∀ {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 1)) S]
        [IsManifold (𝓡 1) ∞ S] {sec : ℝ × S → Q.E},
        ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 1)) IQ ∞ sec →
        pullback (𝓘(ℝ, ℝ).prod (𝓘(ℝ, ℝ).prod (𝓡 1))) D.IP
          (fun w : ℝ × (ℝ × S) => T (w.1, (w.2.1, sec w.2)))
          (D.bundle.chernSimonsForm I D.IP (k := 1) D.form ⟨D.connection, D.isConnection⟩) = 0 := by
  let _ := Q.prodTotalChartedSpace (H' := HQ) (HX := ℝ) ℝ
  have := Q.isManifold_prodTotal IQ 𝓘(ℝ, ℝ) ℝ
  have hR := hQ.prod 𝓘(ℝ, ℝ) ℝ
  let C : ∀ z : (Q.prod ℝ (Homeomorph.refl (ℝ × Y))).E,
      TangentSpace (𝓘(ℝ, ℝ).prod IQ) z →L[ℝ] GroupLieAlgebra I G :=
    fun z => D.connection (K z) ∘L mfderiv (𝓘(ℝ, ℝ).prod IQ) D.IP K z
  have hC : PrincipalBundle.IsConnection I (𝓘(ℝ, ℝ).prod IQ)
      (Q.prod ℝ (Homeomorph.refl (ℝ × Y))) hR C :=
    PrincipalBundle.isConnection_comp_mfderiv hR (hQ := D.isSmooth) hK.1
      (fun g z => hK.2.1 g z.1 z.2) D.isConnection
  have hd3 : Module.finrank ℝ (ℝ × EY) ≤ 3 := by
    rw [Module.finrank_prod, Module.finrank_self]
    omega
  obtain ⟨T, hT, hT0, hT1⟩ := D.exists_homotopy (𝓘(ℝ, ℝ).prod IY) hd3 _
    (Q.prod ℝ (Homeomorph.refl (ℝ × Y))) hR C hC
    K ⟨hK.1, fun g z => hK.2.1 g z.1 z.2, fun _ => rfl⟩ K' ⟨hK'.1, fun g z => hK'.2.1 g z.1 z.2,
      fun z => (hK'.2.2 z).trans (hK.2.2 z).symm⟩
  obtain ⟨g, hg, hgT, hg0⟩ := PrincipalBundle.PullsBackToProd.exists_base (pol := D.form)
    (show Module.finrank ℝ (ℝ × EY) < 4 by omega) D.isSmooth hR D.isConnection
    D.pullback_chernWeilForm hT
  change ℝ × (ℝ × Q.E) → D.bundle.E at T
  have hTs : ContMDiff (𝓘(ℝ, ℝ).prod (𝓘(ℝ, ℝ).prod IQ)) D.IP ∞ T := hT.1
  have hTA : ∀ w : ℝ × (ℝ × Q.E), D.connection (T w) ∘L
      mfderiv (𝓘(ℝ, ℝ).prod (𝓘(ℝ, ℝ).prod IQ)) D.IP T w =
        A w.2.1 w.2.2 ∘L mfderiv (𝓘(ℝ, ℝ).prod (𝓘(ℝ, ℝ).prod IQ)) IQ
          ((Prod.snd : ℝ × Q.E → Q.E) ∘ Prod.snd) w := fun w => by
    refine (hT.2.2 w).trans ((congrArg (fun L : (ℝ × EQ) →L[ℝ] GroupLieAlgebra I G =>
      L ∘L (mfderiv (𝓘(ℝ, ℝ).prod (𝓘(ℝ, ℝ).prod IQ)) (𝓘(ℝ, ℝ).prod IQ) Prod.snd w :
        (ℝ × (ℝ × EQ)) →L[ℝ] ℝ × EQ)) (hK.2.2 w.2)).trans ?_)
    rw [mfderiv_comp w (contMDiff_snd.mdifferentiableAt (n := ∞) (by simp))
      (contMDiff_snd.mdifferentiableAt (n := ∞) (by simp))]
    rfl
  have hTf : ∀ {EM HM M : Type} [NormedAddCommGroup EM] [NormedSpace ℝ EM] [TopologicalSpace HM]
      {IM : ModelWithCorners ℝ EM HM} [TopologicalSpace M] [ChartedSpace HM M]
      {f : M → ℝ × (ℝ × Q.E)} (_ : ContMDiff IM (𝓘(ℝ, ℝ).prod (𝓘(ℝ, ℝ).prod IQ)) ∞ f) (m : M),
      D.connection (T (f m)) ∘L mfderiv IM D.IP (T ∘ f) m =
        A (f m).2.1 (f m).2.2 ∘L mfderiv IM IQ (fun m => (f m).2.2) m := by
    intro EM HM M _ _ _ IM _ _ f hf m
    refine (comp_mfderiv_comp (hTs.mdifferentiable (by simp)) (hf.mdifferentiable (by simp))
      D.connection m).trans ?_
    rw [hTA, ContinuousLinearMap.comp_assoc]
    refine congrArg (A (f m).2.1 (f m).2.2 ∘L ·) ?_
    exact (mfderiv_comp m (g := (Prod.snd : ℝ × Q.E → Q.E) ∘ Prod.snd)
      ((contMDiff_snd.comp contMDiff_snd).mdifferentiableAt (n := ∞) (by simp))
      (hf.mdifferentiableAt (by simp))).symm
  refine ⟨T, g, hTs, fun t => ?_, hT0, hT1, hg, fun s t q => hgT s (t, q), hg0, ?_⟩
  · have hj : ContMDiff (𝓘(ℝ, ℝ).prod IQ) (𝓘(ℝ, ℝ).prod (𝓘(ℝ, ℝ).prod IQ)) ∞
        fun z : ℝ × Q.E => (z.1, (t, z.2)) :=
      contMDiff_fst.prodMk (contMDiff_const.prodMk contMDiff_snd)
    exact ⟨hTs.comp hj, fun g s q => hT.2.1 g s (t, q), fun z => hTf hj z⟩
  · intro S _ _ _ sec hsec
    have hρ : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 1)) (𝓘(ℝ, ℝ).prod IQ) ∞ fun p : ℝ × S => (p.1, sec p) :=
      contMDiff_fst.prodMk hsec
    have h1 : ContMDiff (𝓘(ℝ, ℝ).prod (𝓘(ℝ, ℝ).prod (𝓡 1))) (𝓘(ℝ, ℝ).prod (𝓘(ℝ, ℝ).prod IQ)) ∞
        fun w : ℝ × (ℝ × S) => (w.1, (w.2.1, sec w.2)) :=
      contMDiff_fst.prodMk (hρ.comp contMDiff_snd)
    have h0 : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 1)) (𝓘(ℝ, ℝ).prod (𝓘(ℝ, ℝ).prod IQ)) ∞
        fun p : ℝ × S => ((0 : ℝ), (p.1, sec p)) :=
      contMDiff_const.prodMk hρ
    refine PrincipalBundle.pullback_chernSimonsForm_eq_zero
      (show Module.finrank ℝ (ℝ × EuclideanSpace ℝ (Fin 1)) ≤ 2 by simp) D.form
      ⟨D.connection, D.isConnection⟩ (hTs.comp h1) (hTs.comp h0) (pr := Prod.snd)
      contMDiff_snd fun w => ?_
    exact (hTf h1 w).trans (hTf (h0.comp contMDiff_snd) w).symm

end Existence

end FurtherTheory
