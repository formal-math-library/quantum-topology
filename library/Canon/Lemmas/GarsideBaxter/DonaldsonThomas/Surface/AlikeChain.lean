/-
Chains of exchanges between two triangulations oriented alike.
-/
import Canon.Lemmas.GarsideBaxter.DonaldsonThomas.Flip.LiftedChart
import Canon.Lemmas.GarsideBaxter.DonaldsonThomas.Surface.FaceDegree
import Canon.Lemmas.GarsideBaxter.DonaldsonThomas.Surface.LiftedExchanges
import Canon.Lemmas.GarsideBaxter.DonaldsonThomas.Surface.MarkedLift
import Canon.Lemmas.GarsideBaxter.DonaldsonThomas.Surface.NondegenerateFlips
import Canon.Lemmas.FareySet.CompatibleFamily
import Canon.Lemmas.FareySet.DiscCusp
import Canon.Lemmas.QuantumTrace.Bridge.CoveringPart
import Canon.Lemmas.QuantumTrace.Bridge.Transport

/-!
# Exchanges between triangulations oriented alike

Two triangulations of `M ∖ P` whose faces preserve one orientation lift to one Farey set, and a
lifted triangulation of the same cusps has as many edges.  So exchanges through triangulations
without self-folded faces lead from the first to one with the lift of the second.

## Main results

* `GarsideBaxter.DonaldsonThomas.exists_equiv_label_eq`: a labelling with the laws of a lifted
  triangulation is a lifted triangulation of the Farey set, up to names of the edges.
* `GarsideBaxter.DonaldsonThomas.exists_exchanges_alike`: the chain of exchanges.
-/

open Filter Topology FareySet FareySet.IdealTriangulation Surface

namespace GarsideBaxter.DonaldsonThomas

section Labels

variable {S X : Type*} [TopologicalSpace S] [TopologicalSpace X] {C : Type*} [CircularOrder C]
  {G : Type*} [Group G] [MulAction G C] [MulAction G X] [SimplyConnectedSpace X] {p : X → S}
  {cusp : C → Filter X} {ι ι' : Type*}

/-- **A labelling with the laws of a lifted triangulation is one, up to names.** -/
theorem exists_equiv_label_eq (T : FareySet.IdealTriangulation G p cusp ι)
    {label : Sym2 C → Option ι'} (h : IsLabelling G label)
    (hsurj : ∀ j, ∃ s, label s = some j) :
    ∃ (U : FareySet.IdealTriangulation G p cusp ι) (ν : ι ≃ ι'),
      ∀ s, (U.label s).map ν = label s := by
  have := T.isFareyAction
  obtain ⟨U, -, hU⟩ := T.exists_reflTransGen_forall_isEdge_of_compatible
    (A := {s | (label s).isSome}) (fun s hs hd => by simp [h.label_eq_none_of_isDiag s hd] at hs)
    fun s hs t ht g => h.not_crosses _ _ hs
      (by show (label _).isSome; rw [h.label_smul]; exact ht)
  have hiff : ∀ s, (U.label s).isSome ↔ (label s).isSome := fun s => by
    refine ⟨fun hs => ?_, fun hs => hU s hs⟩
    by_contra hn
    obtain ⟨t, ht, hc⟩ := h.exists_crosses s
      (fun hd => by simp [U.label_eq_none_of_isDiag s hd] at hs) (by simpa using hn)
    exact U.not_crosses s t hs (hU t ht) hc
  choose s hs using U.exists_label_eq
  have hex : ∀ i, ∃ j, label (s i) = some j := fun i =>
    Option.isSome_iff_exists.1 ((hiff _).1 (by rw [hs]; rfl))
  choose f hf using hex
  have hinj : Function.Injective f := fun i j hij => by
    obtain ⟨g, hg⟩ := h.exists_smul_eq _ _ _ (hf i) (hij ▸ hf j)
    have := congrArg U.label hg
    rw [U.label_smul, hs, hs] at this
    exact Option.some.inj this
  have hall : ∀ t i, U.label t = some i → label t = some (f i) := fun t i hti => by
    obtain ⟨g, hg⟩ := U.exists_smul_eq _ _ _ (hs i) hti
    rw [← hg, h.label_smul, hf]
  have hbij : Function.Bijective f := ⟨hinj, fun j => by
    obtain ⟨t, ht⟩ := hsurj j
    obtain ⟨i, hi⟩ := Option.isSome_iff_exists.1 ((hiff t).2 (by rw [ht]; rfl))
    exact ⟨i, Option.some.inj ((hall t i hi).symm.trans ht)⟩⟩
  refine ⟨U, Equiv.ofBijective f hbij, fun t => ?_⟩
  cases hti : U.label t with
  | none => exact (Option.not_isSome_iff_eq_none.1 fun hh => by
      simpa [hti] using (hiff t).2 hh).symm
  | some i => exact (hall t i hti).symm

end Labels

universe u

variable {M : Type u} [TopologicalSpace M] {g b : ℕ} {P : Finset M} {n n' : ℕ} {ι ι' : Type*}

/-- **Exchanges lead to a triangulation oriented alike.**  Let the faces of two triangulations
without self-folded faces preserve one orientation of a model triangle.  Then proper exchanges
lead from the first to a triangulation that has the lift of the second, up to names of edges. -/
theorem exists_exchanges_alike (hM : Surface.IsOfType M g b 0) {o : TopManifold.Orientation 2 M}
    {D : Type u} [TopologicalSpace D] {τ : Surface.IdealTriangulation D Unit (Fin 3)}
    {o₀ : TopManifold.Orientation 2 D}
    {μ : Surface.IdealTriangulation ↥((P : Set M)ᶜ) (Fin n) ι}
    {μ' : Surface.IdealTriangulation ↥((P : Set M)ᶜ) (Fin n') ι'}
    (hμ : ∀ f, Function.Injective (μ.side f)) (hμ' : ∀ f, Function.Injective (μ'.side f))
    {χ : Fin n → D → ↥((P : Set M)ᶜ)} {χ' : Fin n' → D → ↥((P : Set M)ᶜ)}
    (hχ : μ.IsFaceMapFamily τ χ) (hχ' : μ'.IsFaceMapFamily τ χ')
    (ho : ∀ f, o₀.PreservesOn o (fun x => (χ f x : M)) Set.univ)
    (ho' : ∀ f, o₀.PreservesOn o (fun x => (χ' f x : M)) Set.univ) :
    ∃ (G C : Type) (_ : Group G) (_ : CircularOrder C) (_ : MulAction G C) (X : Type)
      (_ : TopologicalSpace X) (_ : MulAction G X) (_ : SimplyConnectedSpace X)
      (p : X → ↥((P : Set M)ᶜ)) (cusp : C → Filter X)
      (U : FareySet.IdealTriangulation G p cusp ι) (ν : ι ≃ ι')
      (μ'' : Surface.IdealTriangulation ↥((P : Set M)ᶜ) (Fin n) ι)
      (π : C × C × C → Fin n × Fin 3) (π' : C × C × C → Fin n' × Fin 3),
      IsCornerMap G U.label μ''.side π ∧ HasFaceLifts p cusp U.label μ'' π ∧
      IsCornerMap G (fun s => (U.label s).map ν) μ'.side π' ∧
      HasFaceLifts p cusp (fun s => (U.label s).map ν) μ' π' ∧
      Relation.ReflTransGen IsProperExchange μ μ'' := by
  classical
  obtain ⟨G, C, _, _, _, X, _, _, _, p, cusp, T, π, hπ, hL⟩ := exists_markedLift hM μ
  obtain ⟨G', C', _, _, _, X', _, _, _, p', cusp', T', π', hπ', hL'⟩ := exists_markedLift hM μ'
  have := locallyPathConnectedSpace_cover T μ
  have := locallyPathConnectedSpace_cover T' μ'
  obtain ⟨Ψ, ρ, φ, hΨ, -, hφ, hφρ⟩ := T.exists_homeomorph_mulEquiv_equiv T'
  -- the bijection of the cusps keeps the sense of every lifted face of the second triangulation
  have hord : ∀ a b c : C, sbtw (φ a) (φ b) (φ c) ↔ sbtw a b c := by
    obtain ⟨d, θ, hd, hdi, hd1, hlim, hθ⟩ := T.exists_disc
    have hθi := angle_injective_of_sbtw_iff hθ T.exists_three
    have hp := T.isQuotientCoveringMap.isCoveringMap.isLocalHomeomorph
    -- a lifted face of the first triangulation
    obtain ⟨e⟩ : Nonempty X := inferInstance
    obtain ⟨f₀, -⟩ := μ.exists_faceMap_eq (p e)
    obtain ⟨v₀, x₀, y₀, h₀, -⟩ := hπ.surj (f₀, 0)
    obtain ⟨L₀, hL₀c, hL₀p, hL₀v, hL₀x, hL₀y⟩ := hL _ _ _ h₀
    refine IsLabelling.sbtw_equiv_iff_of_forall_isCorner T'.isLabelling φ fun v x y h => ?_
    obtain ⟨L, hLc, hLp, hLv, hLx, hLy⟩ := hL' _ _ _ h
    have hback : ∀ c : C', Tendsto Ψ.symm (cusp' c) (cusp (φ.symm c)) := fun c => by
      conv_lhs => rw [← φ.apply_symm_apply c]
      rw [← hφ, tendsto_map'_iff]
      have e : (Ψ.symm ∘ Ψ : X → X) = id := funext fun z => Ψ.symm_apply_apply z
      rw [e]
      exact tendsto_id
    -- the cusps at the vertices of a lifted face, from its vertex `k` on
    have key : ∀ (k : Fin 3) {L : idealTriangle → X} (a₀ a₁ a₂ : C),
        a₀ ≠ a₁ → a₁ ≠ a₂ → a₀ ≠ a₂ →
        Tendsto L (vertexFilter k) (cusp a₀) → Tendsto L (vertexFilter (k + 1)) (cusp a₁) →
        Tendsto L (vertexFilter (k + 2)) (cusp a₂) →
        ∃ w : Fin 3 → C, Function.Injective (fun j => θ (w j)) ∧
          (∀ j, Tendsto L (vertexFilter j) (cusp (w j))) ∧ w k = a₀ ∧ w (k + 1) = a₁ ∧
            w (k + 2) = a₂ := by
      intro k L a₀ a₁ a₂ n1 n2 n3 h1 h2 h3
      refine ⟨fun j => ![a₀, a₁, a₂] (j - k), fun i j hij => ?_, fun j => ?_, ?_, ?_, ?_⟩
      · have := hθi hij
        simp only at this
        generalize hi : i - k = i', hj : j - k = j' at this
        have : i' = j' := by
          fin_cases i' <;> fin_cases j' <;> simp_all [n1.symm, n2.symm, n3.symm]
        rw [← hi, ← hj] at this
        exact sub_left_injective this
      · generalize hj : j - k = j'
        obtain rfl : j = j' + k := by rw [← hj, sub_add_cancel]
        fin_cases j'
        · simpa using h1
        · simpa [add_comm] using h2
        · simpa [add_comm] using h3
      · simp
      · simp
      · simp
    have hdist : ∀ {C₀ : Type} [CircularOrder C₀] {a a' a'' : C₀}, sbtw a a' a'' →
        a ≠ a' ∧ a' ≠ a'' ∧ a ≠ a'' := fun hs => ⟨fun e => sbtw_irrefl_left (e ▸ hs),
      fun e => sbtw_irrefl_right (e ▸ hs), fun e => sbtw_irrefl_left_right (e ▸ hs)⟩
    obtain ⟨d1, d2, d3⟩ := hdist h₀.1
    obtain ⟨d1', d2', d3'⟩ := hdist h.1
    obtain ⟨w₀, hw₀i, hw₀t, e0, e1, e2⟩ := key _ v₀ x₀ y₀ d1 d2 d3 hL₀v hL₀x hL₀y
    obtain ⟨w, hwi, hwt, f0, f1, f2⟩ := key (π' (v, x, y)).2 (L := fun z => Ψ.symm (L z))
      (φ.symm v) (φ.symm x) (φ.symm y) (φ.symm.injective.ne d1') (φ.symm.injective.ne d2')
      (φ.symm.injective.ne d3') ((hback v).comp hLv) ((hback x).comp hLx) ((hback y).comp hLy)
    have hcyc : ∀ (k : Fin 3) (w : Fin 3 → C),
        sbtw (w 0) (w 1) (w 2) ↔ sbtw (w k) (w (k + 1)) (w (k + 2)) := fun k w => by
      fin_cases k
      · rfl
      · exact ⟨SBtw.sbtw.cyclic_left, SBtw.sbtw.cyclic_right⟩
      · exact ⟨SBtw.sbtw.cyclic_right, SBtw.sbtw.cyclic_left⟩
    have hiff := sbtw_lift_iff hM hχ hχ' ho ho' hp hd hdi hd1 hL₀c
      (Ψ.symm.continuous.comp hLc) hL₀p
      (fun z => by
        show p (Ψ.symm (L z)) = _
        rw [← hΨ, Ψ.apply_symm_apply]
        exact hLp z)
      hw₀i hwi (fun j => (hlim _).comp (hw₀t j)) (fun j => (hlim _).comp (hwt j))
    have h1 : sbtw (θ (w₀ 0)) (θ (w₀ 1)) (θ (w₀ 2)) := by
      rw [← hθ, hcyc (π (v₀, x₀, y₀)).2, e0, e1, e2]
      exact h₀.1
    have h2 := hiff.1 h1
    rw [← hθ, hcyc (π' (v, x, y)).2, f0, f1, f2] at h2
    exact h2
  have hlab := T'.isLabelling.comp_equiv ρ φ hφρ hord
  obtain ⟨U, ν, hν⟩ := exists_equiv_label_eq T hlab fun j => by
    obtain ⟨s, hs⟩ := T'.exists_label_eq j
    exact ⟨Sym2.map φ.symm s, by simpa [Sym2.map_map] using hs⟩
  have hfun : (fun s => (U.label s).map ν) = fun s => T'.label (Sym2.map φ s) := funext hν
  have hπU : IsCornerMap G (fun s => (U.label s).map ν) μ'.side
      (fun t => π' (φ t.1, φ t.2.1, φ t.2.2)) := hfun ▸ hπ'.comp_equiv ρ φ hφρ hord
  have hLU : HasFaceLifts p cusp (fun s => (U.label s).map ν) μ'
      (fun t => π' (φ t.1, φ t.2.1, φ t.2.2)) := hfun ▸ hL'.comp_homeomorph Ψ φ hΨ hφ hord
  have hcm : IsCornerMap G U.label (μ'.relabel ν.symm).side
      (fun t => π' (φ t.1, φ t.2.1, φ t.2.2)) := by
    have hc : ∀ v x y, IsCorner (fun s => (U.label s).map ν) v x y ↔ IsCorner U.label v x y :=
      fun v x y => by simp only [IdealTriangulation.IsCorner, Option.isSome_map]
    refine ⟨fun v x y h => ?_, fun v x y h => hπU.rotate _ _ _ ((hc _ _ _).2 h), fun c => ?_,
      fun v x y v' x' y' h h' => hπU.eq_iff _ _ _ _ _ _ ((hc _ _ _).2 h) ((hc _ _ _).2 h')⟩
    · have := hπU.label_eq _ _ _ ((hc _ _ _).2 h)
      obtain ⟨i, hi, he⟩ := Option.map_eq_some_iff.1 this
      rw [hi, Surface.IdealTriangulation.relabel_side, ← he, Equiv.symm_apply_apply]
    · obtain ⟨v, x, y, h, e⟩ := hπU.surj c
      exact ⟨v, x, y, (hc _ _ _).1 h, e⟩
  have : Finite ι := T.finite_index
  have := Fintype.ofFinite ι
  have := T.isFareyAction
  obtain ⟨σ, hchain⟩ := exists_reflTransGen_isFlip_nondegenerate T U
    ((forall_side_injective_iff T hπ).1 hμ)
    ((forall_side_injective_iff U hcm).1 fun f => ν.symm.injective.comp (hμ' f))
  obtain ⟨μ'', π'', hπ'', hL'', hc⟩ := exists_reflTransGen_isProperExchange hchain hπ hL
  have hre : (fun s => ((U.reindex σ).label s).map (σ.trans ν)) = fun s => (U.label s).map ν := by
    funext s
    show ((U.label s).map σ.symm).map (σ.trans ν) = _
    rw [Option.map_map]
    congr 1
    funext i
    simp
  exact ⟨G, C, _, _, _, X, _, _, _, p, cusp, U.reindex σ, σ.trans ν, μ'', π'', _, hπ'', hL'',
    hre.symm ▸ hπU, hre.symm ▸ hLU, hc⟩

end GarsideBaxter.DonaldsonThomas
