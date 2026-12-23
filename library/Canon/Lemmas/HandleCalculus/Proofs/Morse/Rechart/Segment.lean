/-
Nodes of one function reduced to pairs of fields with one ordered function.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Morse.BirthNodes.NewNode
import Canon.Lemmas.HandleCalculus.Proofs.Morse.FieldNodes.Exists
import Canon.Lemmas.HandleCalculus.Proofs.Morse.FieldNodes.Unique
import Canon.Lemmas.HandleCalculus.Proofs.Ends.Compact
import Canon.Lemmas.HandleCalculus.Proofs.Ends.GeneralPosition
import Canon.Lemmas.HandleCalculus.Proofs.Morse.Rechart.Chain
import Canon.Lemmas.HandleCalculus.Proofs.Morse.Rechart.Ordered

/-!
# Reduction to one ordered function

Two fields with nodes which are linear in common strict charts are the ends of a segment which,
after a common push, has no orbit descending in the class of the index.  Each member then has an
ordered function, and one ordered function serves an interval of parameters.  So on a manifold with
standard ends any two nodes of one tame Morse function are joined as soon as two nodes are whose
fields are standard pseudo-gradients of one ordered function and agree near its critical points,
and their cuts may be taken to be the level between the indices one and two.  A closed manifold
is the case of empty ends.

## Main definitions

* `HandleCalculus.Rechart.IsOrderedPair h a b X Y`: the pairs to which all is reduced.

## Main results

* `HandleCalculus.Rechart.eqvGen_of_orderedPairs_of_ends`,
  `HandleCalculus.Rechart.areKeptJoined_of_orderedPairs`: with standard ends;
* `HandleCalculus.Rechart.eqvGen_of_orderedPairs`: for steps between fields with nodes;
* `HandleCalculus.Rechart.areNodesJoined_of_orderedPairs`: for the moves of nodes.
-/

noncomputable section

open Set Filter Function Module Canon
open scoped Manifold ContDiff Topology

namespace HandleCalculus.Rechart

open Cerf GeneralPosition

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M]
  [IsManifold (𝓡 4) ∞ M]

/-- Two pseudo-gradients of the Morse function `h`, equal near its critical points, whose linear
zeros have distinct values ordered by the index: at most one below `a`, two between `a` and `b`,
at least three above `b`. -/
structure IsOrderedPair (h : M → ℝ) (a b : ℝ) (X Y : M → EuclideanSpace ℝ (Fin 4)) : Prop where
  isMorse : IsMorseFunction (𝓡 4) h
  left : IsPseudoGradient h X
  right : IsPseudoGradient h Y
  exists_index : ∃ i : {p // IsCriticalPoint (𝓡 4) h p} → ℕ,
    (∀ q, IsLinearZero X q.1 (i q)) ∧ HasOrderedValues (fun q => h q.1) i a b
  eventuallyEq : ∀ p, IsCriticalPoint (𝓡 4) h p → Y =ᶠ[𝓝 p] X

namespace IsOrderedPair

variable {h : M → ℝ} {a b : ℝ} {X Y : M → EuclideanSpace ℝ (Fin 4)}

/-- The pair may be exchanged. -/
theorem symm (H : IsOrderedPair h a b X Y) : IsOrderedPair h a b Y X where
  isMorse := H.isMorse
  left := H.right
  right := H.left
  exists_index :=
    let ⟨i, hi, hv⟩ := H.exists_index
    ⟨i, fun q => (hi q).congr (H.eventuallyEq q.1 q.2), hv⟩
  eventuallyEq p hp := (H.eventuallyEq p hp).symm

/-- The zeros of index at most one are those below `a`. -/
theorem neg_iff (H : IsOrderedPair h a b X Y) (p : M) (k : ℕ) (hp : IsLinearZero X p k) :
    h p - a < 0 ↔ k ≤ 1 := by
  obtain ⟨i, hi, hv⟩ := H.exists_index
  set q : {p // IsCriticalPoint (𝓡 4) h p} := ⟨p, H.left.eq_zero_iff.1 hp.field_eq_zero⟩
  rw [← (hi q).unique hp, sub_neg]
  refine ⟨fun hlt => by_contra fun hk => ?_, hv.low q⟩
  rcases Nat.lt_or_ge (i q) 3 with h3 | h3
  · exact lt_asymm hlt (hv.middle q (by omega)).1
  · exact lt_asymm hlt (hv.lt.trans (hv.high q h3))

/-- The level `a` is a cut. -/
theorem isFlowCut (H : IsOrderedPair h a b X Y) :
    IsFlowCut X fun x => h x - a where
  contMDiff := H.isMorse.1.sub contMDiff_const
  pos x hx := by
    rw [show (fun x => h x - a) = fun x => h x + -a from funext fun x => sub_eq_add_neg _ _,
      differential_add_const H.isMorse.1]
    refine H.left.pos x fun hc => ?_
    obtain ⟨i, -, hv⟩ := H.exists_index
    have hne : h x ≠ a := by
      rcases Nat.lt_trichotomy (i ⟨x, hc⟩) 2 with h2 | h2 | h2
      · exact (hv.low ⟨x, hc⟩ (by omega)).ne
      · exact (hv.middle ⟨x, hc⟩ h2).1.ne'
      · exact (hv.lt.trans (hv.high ⟨x, hc⟩ h2)).ne'
    exact hne (sub_eq_zero.1 hx)

end IsOrderedPair

variable [T2Space M] [SigmaCompactSpace M] {E : Ends 4 M}
  {R : (M → EuclideanSpace ℝ (Fin 4)) × Node M → (M → EuclideanSpace ℝ (Fin 4)) × Node M → Prop}

/-- Two fields with nodes, standard pseudo-gradients of one function, equal near its critical
points and linear in strict charts there, are joined if ordered pairs are. -/
theorem eqvGen_of_eventuallyEq
    (hsweep : ∀ h a b X φ N Y ψ N', IsOrderedPair h a b X Y → E.IsTame h → E.IsStdField X →
      E.IsStdField Y → IsFieldNode X φ N → E.IsStdCut N.cut → IsFieldNode Y ψ N' →
      E.IsStdCut N'.cut → Relation.EqvGen R (X, N) (Y, N'))
    {g : M → ℝ} (hg : E.IsMorse g) {V W : M → EuclideanSpace ℝ (Fin 4)}
    {φ ψ : ℝ → M → M} {N N' : Node M} (hV : E.IsGradient g V) (hN : IsFieldNode V φ N)
    (hNs : E.IsStdCut N.cut) (hW : E.IsGradient g W) (hN' : IsFieldNode W ψ N')
    (hNs' : E.IsStdCut N'.cut)
    {i : {p // IsCriticalPoint (𝓡 4) g p} → ℕ}
    {e : {p // IsCriticalPoint (𝓡 4) g p} → OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin 4))}
    (he : ∀ q, IsStrictChart g V q.1 (i q) (e q))
    (hVW : ∀ p, IsCriticalPoint (𝓡 4) g p → W =ᶠ[𝓝 p] V) :
    Relation.EqvGen R (V, N) (W, N') := by
  classical
  have : Finite {p // IsCriticalPoint (𝓡 4) g p} := hg.finite_setOf_isCriticalPoint.to_subtype
  let c := {p // IsCriticalPoint (𝓡 4) g p}
  obtain ⟨K₀, hK₀, hK₀c⟩ := hg.exists_compact_mem_interior
  obtain ⟨S, hS, hdisS⟩ := hg.finite_setOf_isCriticalPoint.t2_separation
  choose O hO hOo hqO using fun q : c => _root_.eventually_nhds_iff.1 (hVW q.1 q.2)
  have hOS : ∀ q : c, IsOpen (O q ∩ (S q.1 ∩ interior K₀)) := fun q =>
    (hOo q).inter ((hS q.1).2.inter isOpen_interior)
  set e₁ : c → OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin 4)) :=
    fun q => (e q).restr (O q ∩ (S q.1 ∩ interior K₀))
  have hcU : ∀ (u : ℝ) (q : c),
      IsLinearChart (fun x => (1 - u) • V x + u • W x) q.1 (i q) (e₁ q) := fun u q =>
    (he q).toIsLinearChart.congr (hOS q) ⟨hqO q, (hS q.1).1, hK₀c q.1 q.2⟩ fun x hx => by
      show (1 - u) • V x + u • W x = V x
      rw [hO q x hx.1]
      module
  have he₁ : ∀ q, (e₁ q).source ⊆ K₀ := fun q x hx => by
    rw [(e q).restr_source' _ (hOS q)] at hx
    exact interior_subset hx.2.2.2
  have hdis : ∀ q q' : c, q ≠ q' → Disjoint (e₁ q).source (e₁ q').source := fun q q' hne => by
    rw [(e q).restr_source' _ (hOS q), (e q').restr_source' _ (hOS q')]
    exact (hdisS q.2 q'.2 fun h => hne (Subtype.ext h)).mono
      (fun _ h => h.2.2.1) fun _ h => h.2.2.1
  have hlin : ∀ {Z : M → EuclideanSpace ℝ (Fin 4)} (q : c), Z =ᶠ[𝓝 q.1] V →
      IsLinearZero Z q.1 (i q) := fun {Z} q hZ =>
    IsLinearZero.congr ⟨(he q).le, e q, (he q).mem_atlas, (he q).mem_source, (he q).map_center,
      (he q).differential_apply⟩ hZ
  have hnode : ∀ {Z : M → EuclideanSpace ℝ (Fin 4)} {ρ : ℝ → M → M} {P : Node M},
      E.IsGradient g Z → IsFieldNode Z ρ P → (∀ q : c, Z =ᶠ[𝓝 q.1] V) →
      ∃ (h : M → ℝ) (a b : ℝ), E.IsMorse h ∧
        (∀ x, IsCriticalPoint (𝓡 4) h x ↔ IsCriticalPoint (𝓡 4) g x) ∧ E.IsGradient h Z ∧
        HasOrderedValues (fun q : c => h q.1) i a b := fun {Z ρ P} hZ hP hZV => by
    have hdesc : ∀ x (A B : c), 2 ≤ i A ∧ i B ≤ 1 ∨ 3 ≤ i A ∧ i B ≤ 2 →
        Tendsto (fun t => ρ t x) atBot (𝓝 A.1) → ¬Tendsto (fun t => ρ t x) atTop (𝓝 B.1) := by
      intro x A B hAB hta htb
      have hA := hlin A (hZV A)
      have hB := hlin B (hZV B)
      rcases Nat.lt_or_ge (i B) 2 with hB1 | hB2
      · have hA0 : 0 < P.cut A.1 := (hP.isFlowCut.ne_zero_of_field_eq_zero
          hA.field_eq_zero).lt_or_gt.resolve_left fun hlt =>
            absurd ((hP.neg_iff _ _ hA).1 hlt) (by omega)
        exact not_tendsto_of_isFlowCut hP.isFlowCut hP.isFlow hA0
          ((hP.neg_iff _ _ hB).2 (by omega)) hta htb
      · have hiB : i B = 2 := by omega
        have hxB := hP.noConnection x A.1 B.1 (i A) hA (by omega) (hiB ▸ hB) hta htb
        subst hxB
        have hAB' : A.1 = B.1 := tendsto_nhds_unique hta (tendsto_const_nhds.congr fun t =>
          (hZ.pseudo.flow_eq_self hP.isFlow B.2 t).symm)
        rw [Subtype.ext hAB'] at hAB
        omega
    obtain ⟨h, a, b, hh, hcrit, hhZ, hv, -⟩ := exists_ordered hg he hZ hP.isFlow hdesc
    exact ⟨h, a, b, hh, hcrit, hhZ, hv⟩
  obtain ⟨gV, aV, bV, hgV, hcV, hgVV, hvV⟩ := hnode hV hN fun q => EventuallyEq.rfl
  obtain ⟨gW, aW, bW, hgW, hcW, hgWW, hvW⟩ := hnode hW hN' fun q => hVW q.1 q.2
  obtain ⟨K₁, hK₁, hK₁e⟩ := mem_cocompact.1 (hV.std.and hW.std)
  have hseg : ∀ (u : ℝ), ∀ x ∉ K₁, (1 - u) • V x + u • W x = E.field x := fun u x hx => by
    obtain ⟨h₁, h₂⟩ := hK₁e hx
    rw [h₁, h₂]
    module
  obtain ⟨Q, e₂, hQs, hQ0, hsub, hQn, hpg, hpgG, hc₂, hno⟩ := hg.exists_add_forall_not_connected
    (G := fun l : Bool => cond l gW gV)
    (fun l => by cases l <;> first | exact hgV.isMorse.1 | exact hgW.isMorse.1)
    (isSmoothFieldFamily_segment hV.pseudo.contMDiff_field hW.pseudo.contMDiff_field)
    (fun _ => ⟨K₁, hK₁, .of_forall hseg⟩) (U₀ := Icc (0 : ℝ) 1) (nonempty_Icc.2 zero_le_one)
    (fun u hu => hV.pseudo.convexComb hW.pseudo hu.1 hu.2) (fun u _ => hcU u) hdis hK₀ he₁
  set U : ℝ → M → EuclideanSpace ℝ (Fin 4) := fun u x => ((1 - u) • V x + u • W x) + Q x
  have hUout : ∀ u, ∀ x ∉ K₀ ∪ K₁, U u x = E.field x := fun u x hx => by
    show (1 - u) • V x + u • W x + Q x = E.field x
    rw [hseg u x fun h => hx (.inr h), hQ0 x fun q h => hx (.inl (he₁ q h)), add_zero]
  have hUs : ∀ u, E.IsStdField (U u) := fun u =>
    mem_of_superset (hK₀.union hK₁).compl_mem_cocompact (hUout u)
  have hUV : ∀ u (q : c), U u =ᶠ[𝓝 q.1] V := fun u q => by
    filter_upwards [hVW q.1 q.2, hQn q] with x h1 h2
    show (1 - u) • V x + u • W x + Q x = V x
    rw [h1, h2, add_zero]
    module
  let J : ℝ → (M → ℝ) → Prop := fun u h => E.IsMorse h ∧
    (∀ x, IsCriticalPoint (𝓡 4) h x ↔ IsCriticalPoint (𝓡 4) g x) ∧
    (∃ a b, HasOrderedValues (fun q : c => h q.1) i a b) ∧ E.IsGradient h (U u)
  let C : ℝ → (M → EuclideanSpace ℝ (Fin 4)) × Node M → Prop := fun u a => u ∈ Icc (0 : ℝ) 1 ∧
    (∀ q : c, a.1 =ᶠ[𝓝 q.1] V) ∧ (∃ ρ, IsFieldNode a.1 ρ a.2 ∧ E.IsStdCut a.2.cut) ∧
    ∃ h, J u h ∧ E.IsGradient h a.1
  -- a generic field for two functions of one parameter
  have hgen : ∀ u ∈ Icc (0 : ℝ) 1, ∀ h h', J u h → J u h' →
      ∃ a : (M → EuclideanSpace ℝ (Fin 4)) × Node M,
      (∀ q : c, a.1 =ᶠ[𝓝 q.1] V) ∧ (∃ ρ, IsFieldNode a.1 ρ a.2 ∧ E.IsStdCut a.2.cut) ∧
      E.IsGradient h a.1 ∧ E.IsGradient h' a.1 := by
    intro u hu h h' hJ hJ'
    let d : {p // IsCriticalPoint (𝓡 4) h p} → c := fun q => ⟨q.1, (hJ.2.1 q.1).1 q.2⟩
    obtain ⟨T, e₃, -, hT0, -, hTn, hTpg, hTG, hc₃, hTno⟩ :=
      hJ.1.exists_add_forall_not_connected (G := fun _ : Unit => h') (fun _ => hJ'.1.isMorse.1)
      (i := fun q => i (d q)) (e := fun q => e₂ (d q))
      (V := fun _ : EuclideanSpace ℝ (Fin 0) => U u) (U₀ := {0})
      (isSmoothFieldFamily_const hJ.2.2.2.pseudo.contMDiff_field)
      (fun _ => ⟨K₀ ∪ K₁, hK₀.union hK₁, .of_forall fun _ => hUout u⟩)
      (singleton_nonempty 0) (fun _ _ => hJ.2.2.2.pseudo) (fun _ _ q => hc₂ u hu (d q))
      (fun q q' hne => (hdis (d q) (d q') fun hd =>
        hne (Subtype.ext (congrArg (fun z : c => z.1) hd))).mono (hsub _) (hsub _))
      hK₀ (fun q => (hsub _).trans (he₁ _))
    have hZ := hTpg 0 rfl
    have hZs : E.IsStdField fun x => U u x + T x :=
      (hUs u).add hK₀ fun x hx => hT0 x fun q h => hx (((hsub _).trans (he₁ _)) h)
    obtain ⟨ρ, hρ⟩ := hZs.exists_isFlowOf hZ.contMDiff_field
    have hZV : ∀ q : c, (fun x => U u x + T x) =ᶠ[𝓝 q.1] V := fun q => by
      filter_upwards [hUV u q, hTn ⟨q.1, (hJ.2.1 q.1).2 q.2⟩] with x h1 h2
      rw [h2, add_zero, h1]
    obtain ⟨P, hP, hPs⟩ := Ends.IsGradient.exists_isFieldNode ⟨hZ, hZs⟩ hJ.1 hρ
      (fun p hp => ⟨_, hlin ⟨p, (hJ.2.1 p).1 (hZ.eq_zero_iff.1 hp)⟩ (hZV _)⟩)
      fun x p q k l hp hk hq hl hta htb => by
        obtain ⟨qa, rfl, rfl⟩ :=
          exists_eq_of_isLinearZero hZ (fun q => (he (d q)).le) (hc₃ 0 rfl) hp
        obtain ⟨qb, rfl, rfl⟩ :=
          exists_eq_of_isLinearZero hZ (fun q => (he (d q)).le) (hc₃ 0 rfl) hq
        refine hTno 0 rfl ρ hρ x qa qb ?_ hta htb
        rw [finrank_euclideanSpace_fin]
        omega
    exact ⟨(_, P), hZV, ⟨ρ, hP, hPs⟩, ⟨hZ, hZs⟩, hTG () 0 rfl hJ'.2.2.2.pseudo, hZs⟩
  have hpair : ∀ u h (a b : M → EuclideanSpace ℝ (Fin 4)), J u h → IsPseudoGradient h a →
      IsPseudoGradient h b →
      (∀ q : c, a =ᶠ[𝓝 q.1] V) → (∀ q : c, b =ᶠ[𝓝 q.1] V) →
      ∃ s t, IsOrderedPair h s t a b := by
    intro u h a b hJ ha hb haV hbV
    obtain ⟨s, t, hv⟩ := hJ.2.2.1
    let d : {p // IsCriticalPoint (𝓡 4) h p} → c := fun q => ⟨q.1, (hJ.2.1 q.1).1 q.2⟩
    refine ⟨s, t, hJ.1.isMorse, ha, hb, ⟨fun q => i (d q), fun q => hlin (d q) (haV _), hv.lt,
      fun q q' hq => Subtype.ext (congrArg (fun z : c => z.1)
        (hv.injective (a₁ := d q) (a₂ := d q') hq)),
      fun q => hv.low (d q), fun q => hv.middle (d q), fun q => hv.high (d q)⟩, fun p hp => ?_⟩
    exact (hbV ⟨p, (hJ.2.1 p).1 hp⟩).trans (haV ⟨p, (hJ.2.1 p).1 hp⟩).symm
  have hsame : ∀ u a b, C u a → C u b → Relation.EqvGen R a b := by
    rintro u ⟨X, P⟩ ⟨Y, P'⟩ ⟨hu, hXV, ⟨ρ, hP, hPs⟩, h, hJ, hX⟩
      ⟨-, hYV, ⟨ρ', hP', hPs'⟩, h', hJ', hY⟩
    obtain ⟨⟨Z, P''⟩, hZV, ⟨σ, hP'', hPs''⟩, hZ, hZ'⟩ := hgen u hu h h' hJ hJ'
    obtain ⟨s, t, h1⟩ := hpair u h X Z hJ hX.pseudo hZ.pseudo hXV hZV
    obtain ⟨s', t', h2⟩ := hpair u h' Y Z hJ' hY.pseudo hZ'.pseudo hYV hZV
    exact .trans _ _ _
      (hsweep h s t X ρ P Z σ P'' h1 hJ.1.isTame hX.std hZ.std hP hPs hP'' hPs'')
      (hsweep h' s' t' Y ρ' P' Z σ P'' h2 hJ'.1.isTame hY.std hZ'.std hP' hPs' hP'' hPs'').symm
  have hJex : ∀ u ∈ Icc (0 : ℝ) 1, ∃ h, J u h := fun u hu => by
    have hU : E.IsGradient g (U u) := ⟨hpg u hu, hUs u⟩
    obtain ⟨ρ, hρ⟩ := hU.std.exists_isFlowOf hU.pseudo.contMDiff_field
    have hdesc : ∀ x (A B : c), 2 ≤ i A ∧ i B ≤ 1 ∨ 3 ≤ i A ∧ i B ≤ 2 →
        Tendsto (fun t => ρ t x) atBot (𝓝 A.1) → ¬Tendsto (fun t => ρ t x) atTop (𝓝 B.1) := by
      intro x A B hAB hta htb
      have hxB := hno u hu ρ hρ x A B (by rw [finrank_self]; have := (he A).le; omega) hta htb
      subst hxB
      have hAB' : A.1 = B.1 := tendsto_nhds_unique hta (tendsto_const_nhds.congr fun t =>
        (hU.pseudo.flow_eq_self hρ B.2 t).symm)
      rw [Subtype.ext hAB'] at hAB
      omega
    obtain ⟨h, a, b, hh, hcrit, hhU, hv, -⟩ := exists_ordered hg he hU hρ hdesc
    exact ⟨h, hh, hcrit, ⟨a, b, hv⟩, hhU⟩
  have hex : ∀ u ∈ Icc (0 : ℝ) 1, ∃ a, C u a := fun u hu =>
    let ⟨h, hJ⟩ := hJex u hu
    let ⟨a, haV, hP, ha, _⟩ := hgen u hu h h hJ hJ
    ⟨a, hu, haV, hP, h, hJ, ha⟩
  -- one ordered function serves the nearby parameters
  have hnear : ∀ u₀ ∈ Icc (0 : ℝ) 1, ∀ᶠ u in 𝓝 u₀, AreChainJoined C R u₀ u := fun u₀ hu₀ => by
    obtain ⟨h, hJ⟩ := hJex u₀ hu₀
    obtain ⟨a₀, ha₀V, hP₀, ha₀, -⟩ := hgen u₀ hu₀ h h hJ hJ
    have hrate : ∀ {Z : M → EuclideanSpace ℝ (Fin 4)}, ContMDiff (𝓡 4) (𝓡 4).tangent ∞
        (fun x => (⟨x, Z x⟩ : TangentBundle (𝓡 4) M)) →
        Continuous fun z : ℝ × M => differential (𝓡 4) 𝓘(ℝ, ℝ) h z.2 (Z z.2) :=
      fun {Z} hZ => (continuous_differential_apply hZ hJ.1.isMorse.1).comp continuous_snd
    have hsum : Continuous fun z : ℝ × M => differential (𝓡 4) 𝓘(ℝ, ℝ) h z.2 (U z.1 z.2) := by
      refine ((((continuous_const (y := (1 : ℝ))).sub continuous_fst).mul
        (hrate hV.pseudo.contMDiff_field)).add
          (continuous_fst.mul (hrate hW.pseudo.contMDiff_field))).add
          (hrate hQs) |>.congr fun z => ?_
      simp only [U, map_add, map_smul, smul_eq_mul, Pi.sub_apply, Pi.mul_apply, Pi.add_apply]
    obtain ⟨K₂, hK₂, hK₂p⟩ := mem_cocompact.1 hJ.1.isTame.pos
    have hpos : ∀ᶠ u in 𝓝 u₀, ∀ x ∈ K₀ ∪ K₁ ∪ K₂, ¬IsCriticalPoint (𝓡 4) h x →
        0 < differential (𝓡 4) 𝓘(ℝ, ℝ) h x (U u x) := by
      refine ((hK₀.union hK₁).union hK₂).eventually_forall_of_forall_eventually fun p _ => ?_
      by_cases hp : IsCriticalPoint (𝓡 4) h p
      · let q : c := ⟨p, (hJ.2.1 p).1 hp⟩
        have hgerm : ∀ᶠ x in 𝓝 p, W x = V x ∧ Q x = 0 := (hVW p q.2).and (hQn q)
        filter_upwards [(continuous_snd.tendsto (u₀, p)).eventually hgerm] with z ⟨h1, h2⟩ hz
        have hUz : ∀ u, U u z.2 = V z.2 := fun u => by
          show (1 - u) • V z.2 + u • W z.2 + Q z.2 = V z.2
          rw [h1, h2, add_zero]
          module
        have := hJ.2.2.2.pseudo.pos z.2 hz
        rwa [hUz] at this ⊢
      · exact ((hsum.tendsto (u₀, p)).eventually
          (eventually_gt_nhds (hJ.2.2.2.pseudo.pos p hp))).mono fun z hz _ => hz
    filter_upwards [hpos] with u hu a b ha hb
    have hJu : J u h := ⟨hJ.1, hJ.2.1, hJ.2.2.1,
      ⟨((isSmoothFieldFamily_segment hV.pseudo.contMDiff_field
        hW.pseudo.contMDiff_field).add_const hQs).contMDiff_field u,
      fun p hp => (hpg u hb.1).eq_zero p ((hJ.2.1 p).1 hp), fun x hx => ?_⟩, hUs u⟩
    swap
    · by_cases hxK : x ∈ K₀ ∪ K₁ ∪ K₂
      · exact hu x hxK hx
      · rw [hUout u x fun h => hxK (.inl h)]
        exact hK₂p fun h => hxK (.inr h)
    exact .trans _ _ _ (hsame u₀ a a₀ ha ⟨hu₀, ha₀V, hP₀, h, hJ, ha₀⟩)
      (hsame u a₀ b ⟨hb.1, ha₀V, hP₀, h, hJu, ha₀⟩ hb)
  have hjoin : AreChainJoined C R (0 : ℝ) 1 :=
    AreChainJoined.of_path (F := id) isPreconnected_Icc hex hnear (left_mem_Icc.2 zero_le_one)
      (right_mem_Icc.2 zero_le_one)
  refine hjoin _ _ ⟨left_mem_Icc.2 zero_le_one, fun q => EventuallyEq.rfl, ⟨φ, hN, hNs⟩, gV,
    ⟨hgV, hcV, ⟨aV, bV, hvV⟩, ?_, hUs 0⟩, hgVV⟩ ⟨right_mem_Icc.2 zero_le_one,
    fun q => hVW q.1 q.2, ⟨ψ, hN', hNs'⟩, gW, ⟨hgW, hcW, ⟨aW, bW, hvW⟩, ?_, hUs 1⟩, hgWW⟩
  · exact hpgG false 0 (left_mem_Icc.2 zero_le_one) (by simpa using hgVV.pseudo)
  · exact hpgG true 1 (right_mem_Icc.2 zero_le_one) (by simpa using hgWW.pseudo)

omit [IsManifold (𝓡 4) ∞ M] [T2Space M] [SigmaCompactSpace M] in
/-- Two fields linear in a common strict chart agree near the critical point. -/
theorem eventuallyEq_of_hasCommonStrictCharts {g : M → ℝ} {V W : M → EuclideanSpace ℝ (Fin 4)}
    (hc : HasCommonStrictCharts g V W) {p : M} (hp : IsCriticalPoint (𝓡 4) g p) : W =ᶠ[𝓝 p] V := by
  obtain ⟨i, e, hi, hi'⟩ := hc p hp
  filter_upwards [e.open_source.eventually_mem hi.mem_source] with x hx
  exact hi.toIsLinearChart.mdifferentiable.mfderiv_injective hx
    ((differential_eq_linField hi'.toIsLinearChart hx).trans
      (differential_eq_linField hi.toIsLinearChart hx).symm)

/-- **Reduction to ordered pairs with standard ends.**  Any two fields with nodes which are
standard pseudo-gradients of one tame Morse function are joined if ordered pairs are, and flow
maps give steps. -/
theorem eqvGen_of_orderedPairs_of_ends
    (hpush : ∀ g, E.IsMorse g → ∀ V φ N, E.IsGradient g V → IsFieldNode V φ N →
      E.IsStdCut N.cut → ∀ ψ : M ≃ₘ⟮𝓡 4, 𝓡 4⟯ M, IsFlowMap ψ →
        Relation.EqvGen R (V, N) (fieldImage ψ V, N.map ψ))
    (hsweep : ∀ h a b X φ N Y ψ N', IsOrderedPair h a b X Y → E.IsTame h → E.IsStdField X →
      E.IsStdField Y → IsFieldNode X φ N → E.IsStdCut N.cut → IsFieldNode Y ψ N' →
      E.IsStdCut N'.cut → Relation.EqvGen R (X, N) (Y, N'))
    {f : M → ℝ} (hf : E.IsMorse f) {X Y : M → EuclideanSpace ℝ (Fin 4)}
    {φ ψ : ℝ → M → M} {N N' : Node M} (hX : E.IsGradient f X) (hN : IsFieldNode X φ N)
    (hNs : E.IsStdCut N.cut) (hY : E.IsGradient f Y) (hN' : IsFieldNode Y ψ N')
    (hNs' : E.IsStdCut N'.cut) : Relation.EqvGen R (X, N) (Y, N') :=
  eqvGen_of_commonCharts hpush (fun g hg V ρ P W ρ' P' hV hP hPs hW hP' hPs' hc => by
    choose i e hi _ using fun q : {p // IsCriticalPoint (𝓡 4) g p} => hc q.1 q.2
    exact eqvGen_of_eventuallyEq hsweep hg hV hP hPs hW hP' hPs' hi fun p hp =>
      eventuallyEq_of_hasCommonStrictCharts hc hp) hf hX hN hNs hY hN' hNs'

/-- Any two nodes of one tame Morse function are joined by moves which are no births if those of
ordered pairs are whose cut is the level between the indices one and two. -/
theorem areKeptJoined_of_orderedPairs
    (hsweep : ∀ h a b X φ (N : Node M) Y ψ (N' : Node M), IsOrderedPair h a b X Y → E.IsTame h →
      E.IsStdField X → E.IsStdField Y → IsFieldNode X φ N → IsFieldNode Y ψ N' →
      N.cut = (fun x => h x - a) → N'.cut = (fun x => h x - a) →
      Relation.EqvGen Node.IsKeptMove N N')
    {f : M → ℝ} (hf : E.IsMorse f) : AreChainJoined E.IsNodeOf Node.IsKeptMove f f := by
  refine areKeptJoined_of_commonCharts (fun g hg V φ N W ψ N' hV hN hNs hW hN' hNs' hc => ?_) hf
  let R : (M → EuclideanSpace ℝ (Fin 4)) × Node M → (M → EuclideanSpace ℝ (Fin 4)) × Node M →
      Prop := fun a b => Relation.EqvGen Node.IsKeptMove a.2 b.2
  choose i e hi _ using fun q : {p // IsCriticalPoint (𝓡 4) g p} => hc q.1 q.2
  have h : Relation.EqvGen R (V, N) (W, N') := by
    refine eqvGen_of_eventuallyEq (fun h a b X ρ P Y σ P' H ht hXs hYs hP hPs hP' hPs' =>
      .rel _ _ ?_) hg hV hN hNs hW hN' hNs' hi fun p hp =>
      eventuallyEq_of_hasCommonStrictCharts hc hp
    have hh : E.IsMorse h := ⟨H.isMorse, ht⟩
    have hXg : E.IsGradient h X := ⟨H.left, hXs⟩
    have hYg : E.IsGradient h Y := ⟨H.right, hYs⟩
    obtain ⟨P₁, hcut, hP₁⟩ := hXg.exists_isFieldNode_of_cut hh hP.isFlow hP.isLinearZero
      H.isFlowCut (ht.isStdCut_sub_const a) H.neg_iff hP.noConnection
    obtain ⟨P₂, hcut', hP₂⟩ := hYg.exists_isFieldNode_of_cut hh hP'.isFlow hP'.isLinearZero
      H.symm.isFlowCut (ht.isStdCut_sub_const a) H.symm.neg_iff hP'.noConnection
    exact .trans _ _ _
      (hXg.eqvGen_isKeptMove hh hP hPs hP₁ (hcut.symm ▸ ht.isStdCut_sub_const a))
      (.trans _ _ _ (hsweep h a b X ρ P₁ Y σ P₂ H ht hXs hYs hP₁ hP₂ hcut hcut')
        (hYg.eqvGen_isKeptMove hh hP₂ (hcut'.symm ▸ ht.isStdCut_sub_const a) hP' hPs'))
  have key : ∀ a b, Relation.EqvGen R a b → Relation.EqvGen Node.IsKeptMove a.2 b.2 := by
    intro a b hab
    induction hab with
    | rel a b hab => exact hab
    | refl a => exact .refl _
    | symm a b _ ih => exact .symm _ _ ih
    | trans a b c _ _ ih ih' => exact .trans _ _ _ ih ih'
  exact key _ _ h

section Closed

variable [CompactSpace M]

omit [SigmaCompactSpace M] in
/-- **Reduction to ordered pairs.**  Any two fields with nodes which are pseudo-gradients of one
Morse function on a closed manifold are joined if ordered pairs are, and flow maps give steps. -/
theorem eqvGen_of_orderedPairs
    (hpush : ∀ g, IsMorseFunction (𝓡 4) g → ∀ V φ N, IsPseudoGradient g V → IsFieldNode V φ N →
      ∀ ψ : M ≃ₘ⟮𝓡 4, 𝓡 4⟯ M, IsFlowMap ψ →
        Relation.EqvGen R (V, N) (fieldImage ψ V, N.map ψ))
    (hsweep : ∀ h a b X φ N Y ψ N', IsOrderedPair h a b X Y → IsFieldNode X φ N →
      IsFieldNode Y ψ N' → Relation.EqvGen R (X, N) (Y, N'))
    {f : M → ℝ} (hf : IsMorseFunction (𝓡 4) f) {X Y : M → EuclideanSpace ℝ (Fin 4)}
    {φ ψ : ℝ → M → M} {N N' : Node M} (hX : IsPseudoGradient f X) (hN : IsFieldNode X φ N)
    (hY : IsPseudoGradient f Y) (hN' : IsFieldNode Y ψ N') :
    Relation.EqvGen R (X, N) (Y, N') :=
  eqvGen_of_orderedPairs_of_ends (E := Ends.ofCompact)
    (fun g hg V ρ P hV hP _ => hpush g hg.isMorse V ρ P hV.pseudo hP)
    (fun h a b V ρ P W σ P' H _ _ _ hP _ hP' _ => hsweep h a b V ρ P W σ P' H hP hP')
    (Ends.isMorse_of_compact hf) (Ends.isGradient_of_compact hX) hN (Ends.isStdCut_of_compact _)
    (Ends.isGradient_of_compact hY) hN' (Ends.isStdCut_of_compact _)

omit [SigmaCompactSpace M] in
/-- Any two nodes of one Morse function on a closed manifold are joined by moves if those of
ordered pairs are joined by moves which are no births when their cut is the level between the
indices one and two. -/
theorem areNodesJoined_of_orderedPairs
    (hsweep : ∀ h a b X φ (N : Node M) Y ψ (N' : Node M), IsOrderedPair h a b X Y →
      IsFieldNode X φ N → IsFieldNode Y ψ N' → N.cut = (fun x => h x - a) →
      N'.cut = (fun x => h x - a) → Relation.EqvGen Node.IsKeptMove N N')
    {f : M → ℝ} (hf : IsMorseFunction (𝓡 4) f) : AreNodesJoined f f :=
  fun N N' ⟨X, φ, hX, hN⟩ ⟨Y, ψ, hY, hN'⟩ => Node.eqvGen_isMove_of_isKeptMove
    (areKeptJoined_of_orderedPairs (E := Ends.ofCompact)
      (fun h a b V ρ P W σ P' H _ _ _ => hsweep h a b V ρ P W σ P' H)
      (Ends.isMorse_of_compact hf) N N'
      ⟨X, φ, Ends.isGradient_of_compact hX, hN, Ends.isStdCut_of_compact _⟩
      ⟨Y, ψ, Ends.isGradient_of_compact hY, hN', Ends.isStdCut_of_compact _⟩)

end Closed

end HandleCalculus.Rechart

end
