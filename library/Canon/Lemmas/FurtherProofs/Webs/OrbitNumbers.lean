/-
Numbers of instantons on cobordisms of webs as numbers of solutions over orbifolds.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Breaks.ClassCharge
import Canon.Lemmas.FurtherProofs.Orbifold.Count.Cardinality
import Canon.Lemmas.FurtherProofs.Orbifold.Count.FamilyNumber
import Canon.Lemmas.FurtherProofs.Orbifold.Official.OrbitClasses
import Canon.Lemmas.FurtherProofs.Orbifold.Symmetry.CarriedOrbits
import Canon.Lemmas.FurtherProofs.Webs.CobordismIndex
import Canon.Lemmas.FurtherProofs.Webs.InstantonReadings
import Canon.Lemmas.FurtherProofs.Webs.StaticInstantons

/-!
# Numbers of instantons on one marked bundle

Instantons of index zero on the marked bundles isomorphic to a given one are isomorphic to
instantons on this bundle, which are solutions over the orbifold with ends.  Two of them are
isomorphic if an automorphism which keeps the markings far out on the ends carries one solution to
the other.  So the number of isomorphism classes is the number of solutions modulo these
automorphisms.

## Main results

* `InstantonWeb.CylinderCobordism.mem_solutions`: instantons are solutions.
* `InstantonWeb.CylinderCobordism.natCard_eq_orbitNumber`: their number.
-/

open scoped Manifold ContDiff
open Set GaugeAnalysis GaugeAnalysis.BifoldConnection FurtherProofs.Orbifold
open FurtherProofs.Orbifold.Official
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace InstantonWeb

/-- Bounded solutions of one equation. -/
private theorem isSolution_problem_iff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} [I.Boundaryless] {M : Type*} [TopologicalSpace M]
    [OrbifoldSpace I M] [MeasurableSpace M] [BorelSpace M] {T : MetricFrame I M 4}
    {F : QuaternionBundle T} {Q : Family F Unit} (hQ : Q.metric () = 1) {A : M → FormSpace} :
    (Q.problem fun _ _ => ()).IsSolution ((), A) ↔
      F.IsSolution (Q.term ()) A ∧ ∃ C, ∀ x, ‖A x‖ ≤ C := by
  obtain ⟨R, -, hR, -⟩ := Q.exists_perturbation ()
  have h1 (x : M) : (Q.metric ()).toFun x = 1 := congrArg (fun G : T.Stretch => G.toFun x) hQ
  refine ⟨fun h => ⟨hR ▸ Family.isSolution_of_metric_eq_one h1 hR h, h.1.2⟩,
    fun ⟨h, hb⟩ => ⟨⟨h.1, hb⟩, funext fun x => ?_, rfl⟩⟩
  refine Eq.trans ?_ (congrFun (Perturbation.isSolution_iff.1 (hR ▸ h)).2 x)
  exact congrArg₂ (· + ·) (QuaternionBundle.equation_of_eq_one h1 (h.1.1.isSmoothAt x))
    (congrFun (congrFun hR A) x).symm

section Basic

variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 3)) H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] {S U w : Set M}

/-- The terms are zero where they are not switched on. -/
private theorem term_eq_zero {A : BifoldAtlas 3 I M S} {η : CollarPerturbation A U w}
    {g : BifoldMetric A} {π : Perturbation A U w} {P : BifoldBundle A}
    {L : SpinLift P (U \ (S ∪ w))} {s : ℝ} (h : η.cutoff s = 0) (h' : η.bump s = 0)
    {C : FrameOneForm A} : η.term g π L s C = 0 := by
  have h1 (u : FrameOneForm A) : (0 : ℝ) • u = 0 := zero_smul ℝ u
  rw [CollarPerturbation.term, h, h', h1, h1, add_zero]

/-- Instantons have the same class if they are isomorphic. -/
private theorem mk_eq_iff {S' U' w' : Set M} {a : FloerData I S U w} {b : FloerData I S' U' w'}
    {S₄ U₄ w₄ : Set (ℝ × M)}
    {X : CylinderCobordism a.metric a.perturbation b.metric b.perturbation S₄ U₄ w₄}
    {x : a.CriticalClass} {y : b.CriticalClass} {T T' : X.ZeroInstanton x y} :
    (Quot.mk _ T : X.ModuliSpace x y) = Quot.mk _ T' ↔ ∃ τ, T.1.1.IsIso T'.1.1 τ :=
  Quotient.eq (r := ⟨fun T T' : X.ZeroInstanton x y => ∃ τ, T.1.1.IsIso T'.1.1 τ,
    fun _ => ⟨_, isIso_refl _⟩, fun ⟨_, h⟩ => ⟨_, isIso_symm h⟩,
      fun ⟨_, h⟩ ⟨_, h'⟩ => ⟨_, isIso_trans h h'⟩⟩)

end Basic

namespace CylinderCobordism

attribute [local instance] borel

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [CompactSpace M] [T2Space M] [ConnectedSpace M] {S U w S' U' w' : Set M}
  {a : FloerData (𝓡 3) S U w} {b : FloerData (𝓡 3) S' U' w'} {S₄ U₄ w₄ : Set (ℝ × M)}
  (X : CylinderCobordism a.metric a.perturbation b.metric b.perturbation S₄ U₄ w₄)
  {ha : ∀ i, Convex ℝ (a.atlas.domain i)} {hb : ∀ i, Convex ℝ (b.atlas.domain i)}
  {α : MarkedConnection a.atlas U w} {β : MarkedConnection b.atlas U' w'}
  {c : MarkedConnection X.atlas U₄ w₄}

local instance : BorelSpace M := ⟨rfl⟩

variable {hX : ∀ i, Convex ℝ (X.atlas.domain i)} {hα : X.left.IsAsymptotic c α (Iic (-1))}
  {hβ : X.right.IsAsymptotic c β (Ici 2)}
  {T : SliceTerm (markedSlice a.metric a.isOriented ha α).quaternions}
  {T' : SliceTerm (markedSlice b.metric b.isOriented hb β).quaternions}
  (haf : Official.IsFree a) (hbf : Official.IsFree b) (hg : X.IsGoodUpTo 0)
  (hU : ∀ t : ℝ, ∃ h : ℝ × (ℝ × M) → ℝ × M, ContinuousOn h (Icc 0 1 ×ˢ (U₄ \ (S₄ ∪ w₄))) ∧
    MapsTo h (Icc 0 1 ×ˢ (U₄ \ (S₄ ∪ w₄))) (U₄ \ (S₄ ∪ w₄)) ∧
      ∀ p ∈ U₄ \ (S₄ ∪ w₄), h (0, p) = p ∧ (h (1, p)).1 = t)
  (hT : IsTermOf a.metric a.isOriented ha a.perturbation α.spin α.isConnection T)
  (hT' : IsTermOf b.metric b.isOriented hb b.perturbation β.spin β.isConnection T')
  (hTr : T.IsRegular) (hTr' : T'.IsRegular) {δ : ℝ} (hδ : 0 < δ)
  (h0 : ∀ s ≤ δ, X.leftEnd.cutoff s = 0 ∧ X.leftEnd.bump s = 0 ∧
    X.rightEnd.cutoff s = 0 ∧ X.rightEnd.bump s = 0)
  (m : (X.bifoldEnds ha hb hα hβ).Model X.isOriented hX (X.sliceTerm ha hb T T') δ)
  {Q : Family m.bundle Unit} (hQ1 : Q.metric () = 1) (hQ : Q.IsCylindrical m.ends)
  (hQt : m.IsTermOf (Q.term ()) (X.endTerm ha hb α β)) {B : {B // c.bundle.IsConnection B}}
  {α₁ : {A // α.bundle.IsConnection A}} {β₁ : {A // β.bundle.IsConnection A}}

include h0 hδ hQt in
/-- The equation over the orbifold. -/
private theorem isSolution_read_iff : m.bundle.IsSolution (Q.term ()) (m.read (B.1 - m.form)) ↔
    (X.bifoldEnds ha hb hα hβ).Solves (X.endTerm ha hb α β) B.1 := by
  refine m.isSolution_read_iff hδ.le hQt ?_ ?_ B.2
  · rintro (i | i) t C ht
    · have h1 := h0 (-t) (by linarith [show -1 * t ≤ 0 + δ from ht])
      exact term_eq_zero h1.1 h1.2.1
    · have h1 := h0 (t - 1) (by linarith [show 1 * t ≤ 1 + δ from ht])
      exact term_eq_zero h1.2.2.1 h1.2.2.2
  · rintro (i | i) t C hC
    · exact X.leftEnd.isOneForm_term _ _ _ _ hC
    · exact X.rightEnd.isOneForm_term _ _ _ _ hC

include hg hTr hTr' hδ h0 hT hT' hQ1 hQt in
/-- Instantons of index zero are regular solutions. -/
private theorem isRegular_read (h : X.IsInstanton (c.withForm B, α.withForm α₁, β.withForm β₁))
    (hi : X.HasIndex (c.withForm B, α.withForm α₁, β.withForm β₁) 0)
    (hs : (Q.problem fun _ _ => ()).IsSolution ((), m.read (B.1 - m.form))) :
    (Q.problem fun _ _ => ()).IsRegular ((), m.read (B.1 - m.form)) := by
  refine Problem.IsRegularTo.isRegular (K := {((), m.read (B.1 - m.form))}) (k := 0) ?_ ⟨hs, rfl⟩
    ((X.hasIndex_withForm_iff ha hb hX hα hβ hT hT' hTr hTr' hδ h0 m hQ1 hQt hi.1).1 hi) le_rfl
  rintro _ ⟨-, rfl⟩ L hL - -
  exact (X.isRegular_withForm_iff ha hb hX hα hβ hT hT' hTr hTr' hδ h0 m hQ1 hQt hi.1 hL).1
    (hg _ h 0 le_rfl hi)

variable {x : T.CriticalClass} {y : T'.CriticalClass}

include haf hbf hδ h0 hQ1 hQt in
/-- **Instantons between given classes** are solutions with limits in the orbits. -/
theorem mem_solutions (h : X.IsInstanton (c.withForm B, α.withForm α₁, β.withForm β₁))
    (hx : Quot.mk _ ⟨α.withForm α₁, h.1⟩ = toClass hT x)
    (hy : Quot.mk _ ⟨β.withForm β₁, h.2.1⟩ = toClass hT' y) :
    ((), m.read (B.1 - m.form)) ∈ (Q.problem fun _ _ => ()).solutions
      {z | z.2 ∈ m.ends.withOrbits (X.endGroup ha hb α β) (X.endOrbits ha hb x y)} := by
  obtain ⟨⟨h1, h2⟩, h3, h4⟩ := (X.isInstanton_withForm_iff ha hb hα hβ B α₁ β₁).1 h
  let z (e) : {A // (X.sliceTerm ha hb T T' e).IsCritical A} := match e with
    | .inl _ => ⟨_, (isCritical_toForm_iff a.metric a.isOriented ha α.isConnection hT α₁.2).2 h1⟩
    | .inr _ => ⟨_, (isCritical_toForm_iff b.metric b.isOriented hb β.isConnection hT' β₁.2).2 h2⟩
  obtain ⟨h5, h6⟩ := m.read_mem_withLimits (X := z) (α := X.endForm ha hb α β α₁.1 β₁.1) B.2
    (fun | .inl _ => α₁.2 | .inr _ => β₁.2) (fun | .inl _ => rfl | .inr _ => rfl) one_pos h4
  refine ⟨(isSolution_problem_iff hQ1).2 ⟨(X.isSolution_read_iff hδ h0 m hQt).2 h3, h5⟩,
    fun e => ⟦z e⟧, ?_, h6⟩
  rintro (i | i)
  · exact (haf.orbit_eq_iff hT).2 ((toClass_eq_mk hT h1 rfl).trans hx)
  · exact (hbf.orbit_eq_iff hT').2 ((toClass_eq_mk hT' h2 rfl).trans hy)

include haf hbf hTr hTr' hδ h0 hQ1 hQt hQ in
/-- Regular solutions with limits in the orbits are instantons. -/
private theorem exists_isInstanton {A : Bifold X.atlas → FormSpace}
    (hA : ((), A) ∈ (Q.problem fun _ _ => ()).solutions
      {z | z.2 ∈ m.ends.withOrbits (X.endGroup ha hb α β) (X.endOrbits ha hb x y)})
    (hr : (Q.problem fun _ _ => ()).IsRegular ((), A)) : ∃ B α₁ β₁,
      ∃ h : X.IsInstanton (c.withForm B, α.withForm α₁, β.withForm β₁),
        X.HasIndex (c.withForm B, α.withForm α₁, β.withForm β₁) 0 ∧
          Quot.mk _ ⟨α.withForm α₁, h.1⟩ = toClass hT x ∧
            Quot.mk _ ⟨β.withForm β₁, h.2.1⟩ = toClass hT' y ∧
              m.bundle.IsGaugeEquivalent (m.read (B.1 - m.form)) A := by
  obtain ⟨hA, s, hs, hAs⟩ := hA
  have (e : Fin 1 ⊕ Fin 1) : ConnectedSpace (X.slices ha hb α β e).Space := match e with
    | .inl _ => inferInstanceAs (ConnectedSpace M)
    | .inr _ => inferInstanceAs (ConnectedSpace M)
  obtain ⟨u, hu, B, hB, hBA, z, α', hz, hα', h1⟩ := m.exists_tendsTo (r := 1)
    (fun | .inl _ => hTr | .inr _ => hTr') hA.1.1 hAs
      (hQ.isAdapted.exists_isSolutionAfter hA.1.1 hA.2) one_pos
  let α₁ : {A // α.bundle.IsConnection A} := ⟨_, (hα' (.inl 0)).1⟩
  let β₁ : {A // β.bundle.IsConnection A} := ⟨_, (hα' (.inr 0)).1⟩
  have h2 : α₁.1 ∈ criticalForms a.metric a.perturbation α.spin :=
    (isCritical_toForm_iff a.metric a.isOriented ha α.isConnection hT α₁.2).1
      ((hα' (.inl 0)).2 ▸ (z (.inl 0)).2)
  have h3 : β₁.1 ∈ criticalForms b.metric b.perturbation β.spin :=
    (isCritical_toForm_iff b.metric b.isOriented hb β.isConnection hT' β₁.2).1
      ((hα' (.inr 0)).2 ▸ (z (.inr 0)).2)
  have h4 : α' = X.endForm ha hb α β α₁.1 β₁.1 := funext fun
    | .inl i => by rw [Subsingleton.elim i 0]; rfl
    | .inr i => by rw [Subsingleton.elim i 0]; rfl
  have h5 : m.bundle.theory.IsField (m.read (B - m.form)) :=
    ⟨m.isConnection_read (isOneForm_sub hB m.isConnection),
      (m.read_mem_withLimits hB (fun e => (hα' e).1) (fun e => (hα' e).2) one_pos h1).1⟩
  have h6 : m.bundle.IsGaugeEquivalent A (m.read (B - m.form)) := ⟨u, hu, hBA.symm⟩
  have hc := Theory.isCondition_of_subsingleton m.bundle.theory fun (_ : Unit) _ => ()
  have h7 : X.IsInstanton (c.withForm ⟨B, hB⟩, α.withForm α₁, β.withForm β₁) :=
    (X.isInstanton_withForm_iff ha hb hα hβ _ _ _).2 ⟨⟨h2, h3⟩,
      (X.isSolution_read_iff (B := ⟨B, hB⟩) hδ h0 m hQt).1 ((isSolution_problem_iff hQ1).1
        (Family.isSolution_of_isGaugeEquivalent hc hA h5 h6)).1, h4 ▸ h1⟩
  have h8 : X.HasLimits (c.withForm ⟨B, hB⟩, α.withForm α₁, β.withForm β₁) :=
    ⟨h7.1, h7.2.1, h7.2.2.1, h7.2.2.2.1⟩
  refine ⟨⟨B, hB⟩, α₁, β₁, h7, (X.hasIndex_withForm_iff ha hb hX hα hβ hT hT' hTr hTr' hδ h0 m hQ1
    hQt h8).2 (hr.hasDimension.of_isGaugeEquivalent (Q.isGaugeInvariant_problem hc) hA.1 h5 h6),
      ?_, ?_, h6.symm⟩
  · exact (toClass_eq_mk hT h2 (hα' (.inl 0)).2).symm.trans
      ((congrArg (toClass hT) (hz (.inl 0))).trans ((haf.orbit_eq_iff hT).1 (hs (.inl 0))))
  · exact (toClass_eq_mk hT' h3 (hα' (.inr 0)).2).symm.trans
      ((congrArg (toClass hT') (hz (.inr 0))).trans ((hbf.orbit_eq_iff hT').1 (hs (.inr 0))))

include haf hbf hg hU hTr hTr' hδ h0 hQ1 hQ hQt in
/-- **The instantons of index zero on one marked bundle** are counted by the number of solutions on
the orbifold modulo automorphisms. -/
theorem natCard_eq_orbitNumber (x : T.CriticalClass) (y : T'.CriticalClass) :
    (Nat.card {q : X.ModuliSpace (toClass hT x) (toClass hT' y) //
      ∃ I, Quot.mk _ I = q ∧ X.IsOn c I.1} : ℤ) =
        m.bundle.orbitNumber (m.ends.symmetries (X.endGroup ha hb α β)) (Q.problem fun _ _ => ())
          {z | z.2 ∈ m.ends.withOrbits (X.endGroup ha hb α β) (X.endOrbits ha hb x y)} 1 := by
  let Z := {t : {B // c.bundle.IsConnection B} × {A // α.bundle.IsConnection A} ×
    {A // β.bundle.IsConnection A} //
      ∃ h : X.IsInstanton (c.withForm t.1, α.withForm t.2.1, β.withForm t.2.2),
        X.HasIndex (c.withForm t.1, α.withForm t.2.1, β.withForm t.2.2) 0 ∧
          Quot.mk _ ⟨α.withForm t.2.1, h.1⟩ = toClass hT x ∧
            Quot.mk _ ⟨β.withForm t.2.2, h.2.1⟩ = toClass hT' y}
  have hZ (t : Z) : ((), m.read (t.1.1.1 - m.form)) ∈ (Q.problem fun _ _ => ()).solutions
      {z | z.2 ∈ m.ends.withOrbits (X.endGroup ha hb α β) (X.endOrbits ha hb x y)} := by
    obtain ⟨t, h, -, hx, hy⟩ := t
    exact X.mem_solutions haf hbf hT hT' hδ h0 m hQ1 hQt h hx hy
  have h𝒰 := QuaternionBundle.innerAutomorphisms_le_symmetries (W := m.ends) fun e =>
    (X.isSymmetryGroup_endGroup haf hbf hT hT' e).innerAutomorphisms_le
  let f (t : Z) : {q : X.ModuliSpace (toClass hT x) (toClass hT' y) //
      ∃ I, Quot.mk _ I = q ∧ X.IsOn c I.1} :=
    ⟨Quot.mk _ ⟨_, t.2⟩, ⟨_, t.2⟩, rfl, _, (isIso_refl c).1, (isIso_refl c).2.2⟩
  refine (Problem.count_one_eq_natCard (f := f) (fun ⟨q, I, hq, hI⟩ => ?_)
    (φ := fun t => ((), m.read (t.1.1.1 - m.form))) (fun t => ?_) (fun A hA hr => ?_)
      (fun t t' => ?_) fun A hA A' hA' hAA' h h1 => ?_).symm
  · obtain ⟨T₀, h, hi, hx, hy⟩ := I
    obtain ⟨B, α₁, β₁, τ, σ, σ', h1⟩ := exists_isStaticIso ha hb hα hβ hi.1.isOverEnds hI
    have h2 := h1.symm.isInstanton h
    have h3 : (Quot.mk _ ⟨α.withForm α₁, h2.1⟩ : a.CriticalClass) = Quot.mk _ ⟨T₀.2.1, h.1⟩ :=
      Quot.sound ⟨σ, h1.isIso_left⟩
    have h4 : (Quot.mk _ ⟨β.withForm β₁, h2.2.1⟩ : b.CriticalClass) = Quot.mk _ ⟨T₀.2.2, h.2.1⟩ :=
      Quot.sound ⟨σ', h1.isIso_right⟩
    exact ⟨⟨(B, α₁, β₁), h2, h1.symm.hasIndex hi, h3.trans hx, h4.trans hy⟩,
      Subtype.ext ((Quot.sound ⟨τ, h1.isIso⟩).trans hq)⟩
  · exact ⟨⟨⟨(hZ t).1.1, (hZ t).1.2, (hZ t).1.3⟩, (hZ t).2⟩, X.isRegular_read hg hT hT' hTr hTr' hδ
      h0 m hQ1 hQt t.2.choose t.2.choose_spec.1 (hZ t).1⟩
  · obtain ⟨B, α₁, β₁, h, hi, hx, hy, h1⟩ := X.exists_isInstanton haf hbf hT hT' hTr hTr' hδ h0 m
      hQ1 hQ hQt ⟨⟨hA.1.1, hA.1.2, hA.1.3⟩, hA.2⟩ hr
    exact ⟨⟨(B, α₁, β₁), h, hi, hx, hy⟩, rfl, .rel _ _ (.inl h1)⟩
  · refine (Subtype.ext_iff.trans mk_eq_iff).trans (Iff.trans (X.exists_isIso_withForm_iff haf hbf m
      hU (B := t.1.1) (B' := t'.1.1) (hZ t).1.1.2 (hZ t').1.1.2) ?_)
    refine Iff.trans ⟨QuaternionBundle.AreSymmetric.symm, QuaternionBundle.AreSymmetric.symm⟩ ?_
    exact (QuaternionBundle.isGaugeEquivalent_coarsen_iff h𝒰 (hZ t).1.1 (hZ t').1.1).symm.trans
      (and_iff_right rfl).symm
  · obtain ⟨U, hU, b, h2, h3⟩ :=
      (QuaternionBundle.isGaugeEquivalent_coarsen_iff h𝒰 hA.1.1 hA'.1.1).1 h
    have h4 : h2.IsImage (Q.problem fun _ _ => ()) (Q.problem fun _ _ => ()) :=
      ⟨fun _ _ => rfl, fun _ _ x hA => X.mem_commutingData haf hbf hT hT' hδ.le hQt (Q.metric ()) U
        hU b h2 _ hA x, fun _ _ => rfl⟩
    have h5 : h4.transfer.isomorphism.pairs A = A' := Prod.ext rfl h3
    exact h5 ▸ (h4.transfer.isomorphism.isRegular_iff ⟨hA.1.1, hA.1.2, hA.1.3⟩).2 h1

end CylinderCobordism

end InstantonWeb
