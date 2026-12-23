/-
Arf invariants on a minimal cycle on which a cup product of winding cochains is odd.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Gompf.DoubleCover
import Canon.Lemmas.HandleCalculus.Proofs.Gompf.KernelForm.Interpolate
import Canon.Lemmas.HandleCalculus.Proofs.Gompf.KernelForm.LiftedDeck
import Canon.Lemmas.HandleCalculus.Proofs.Gompf.KernelForm.LiftedFamily
import Canon.Lemmas.HandleCalculus.Proofs.Gompf.KernelForm.OddKernel
import Canon.Lemmas.HandleCalculus.Proofs.Gompf.KernelForm.SheetFamily
import Canon.Lemmas.HandleCalculus.Proofs.Gompf.KernelForm.UnsignedRoot
import Canon.Lemmas.HandleCalculus.Proofs.Gompf.LocalSystem.CycleRoot

/-!
# Arf invariants on a minimal cycle with an odd cup product

Let a turn cochain of a minimal cycle have the cup product of two winding cochains as its
coboundary, and let this cup product be odd on the cycle.  A neighbourhood of the cycle has a double
cover by the square roots of one of the two maps to the circle.  On this cover there is a system of
rank one over the Laurent polynomials in two variables with the sign `-1` on the small circles about
the cycle.  The form on the kernel of a lifted map shows that the Arf invariants over the triangles
of the cycle have the sum zero.

## Main results

* `HandleCalculus.Gompf.IsTurnCochain.exists_deckSystem`: the system on the double cover.
* `HandleCalculus.Gompf.sum_tubeParity_eq_zero_of_lift`: the parities of the curves.
* `HandleCalculus.Gompf.exists_dotProduct_eq_zero_of_odd`: the Arf invariants.
-/

open Set Function Filter Topology Canon Canon.EdgeTwist
open HandleCalculus.Wall
open scoped Manifold ContDiff Matrix

noncomputable section

namespace HandleCalculus.Gompf

variable {M N Z : ClosedFour} {c : RootCover M Z} {h : M.carrier ≃ₜ N.carrier}

/-- **The system on the double cover** of the complement of `P` in `V₁`, with its deck
transformation.  Modulo two it extends to the cover of `V₁`. -/
theorem IsTurnCochain.exists_deckSystem {P V V₁ : Set N.carrier} {u v : C(V, Circle)}
    {κ : SingularSimplex N.carrier 1 → ZMod 2} (hκ : IsTurnCochain P u v 1 κ)
    (hcv : ∀ x ∈ c.base, ∃ hx : h x ∈ V, c.value x = v ⟨h x, hx⟩) {S R : Type} [CommRing S]
    [CommRing R] [CharP R 2] (ψ : S →+* R) {t s : Sˣ} {τ σ : S →+* S} (ht : τ t = (t⁻¹ : Sˣ))
    (hs : τ s = (s⁻¹ : Sˣ)) (ht' : σ t = -t) (hs' : σ s = s)
    (hWQ : c.liftSet (h ⁻¹' (V₁ \ P)) ⊆ c.liftSet (h ⁻¹' V₁)) :
    ∃ (θ : EdgeTwist (c.liftSet (h ⁻¹' (V₁ \ P))) S) (η : EdgeTwist (c.liftSet (h ⁻¹' V₁)) R)
      (D : SystemMap θ θ σ), θ.mapRing τ = θ.inv ∧
      θ.mapRing ψ = η.comap ⟨inclusion hWQ, continuous_inclusion hWQ⟩ ∧ D.map = c.deck _ ∧
      (∀ x, σ (D.unit x) * D.unit (D.map x) = s) ∧ (∀ x, τ (D.unit x) * D.unit x = 1) ∧
      ∀ {φ : CellModel 2 2 → N.carrier} {φ' : CellModel 2 2 → Z.carrier},
        IsOpenEmbedding (complexTube φ) → range (complexTube φ) ⊆ V →
        (∀ p, complexTube φ p ∈ P ↔ p.2 = 0) → (∀ p, c.proj (φ' p) = h.symm (φ p)) →
        ∀ γ : SingularSimplex (c.liftSet (h ⁻¹' (V₁ \ P))) 1, (∀ t, (γ t : Z.carrier) =
          complexTube φ' (0, Circle.exp (2 * Real.pi * t 1))) → θ.val γ = -1 := by
  have hV (A) (z : c.liftSet A) := hcv _ (c.proj_mem_base A z)
  let q (A : Set M.carrier) : C(c.liftSet A, V) :=
    ⟨fun z => ⟨h (c.proj z), (hV A z).1⟩, by fun_prop⟩
  let q' : C(c.liftSet (h ⁻¹' (V₁ \ P)), ↥(V \ P)) :=
    ⟨fun z => ⟨h (c.proj z), (hV _ z).1, (c.proj_mem _ z).2⟩, by fun_prop⟩
  have hw (A) (z : c.liftSet A) : c.root A z ^ 2 = v (q A z) := (c.root_sq A z).trans (hV A z).2
  let D := hκ.rootDeck (q := q') (hw _) ht' hs'
    (fun z => Subtype.ext (congrArg h (c.proj_deck _ z))) (c.root_deck _)
  refine ⟨_, unsignedRootTwist u (hw _) (Units.map (ψ : S →* R) t) (Units.map (ψ : S →* R) s), D,
    hκ.rootTwist_mapRing_eq_inv _ ht hs, ?_, rfl, fun x => ?_, fun x => ?_, ?_⟩
  · exact (hκ.unsignedRootTwist_comap (q' := q') (hw _) _ (fun _ => rfl) (hw _)
      (fun z => congrArg (fun q => q.1.2) (c.isOpenEmbedding_incl.injective
        ((c.incl_coords _ z).trans (c.incl_coords _ ⟨z, hWQ z.2⟩).symm))) t s ψ).symm
  · have h1 := map_zpow (Units.map (σ : S →* S)) s (rootSheet (c.root _ x))
    rw [show Units.map (σ : S →* S) s = s from Units.ext hs'] at h1
    have h2 : rootSheet (c.root _ (c.deck _ x)) = 1 - rootSheet (c.root _ x) := by
      rw [c.root_deck, rootSheet_neg]
    refine (congrArg₂ (· * ·) (congrArg Units.val h1)
      (congrArg (fun k => ((s ^ k : Sˣ) : S)) h2)).trans ?_
    rw [← Units.val_mul, ← zpow_add, add_sub_cancel, zpow_one]
  · have h1 := map_zpow (Units.map (τ : S →* S)) s (rootSheet (c.root _ x))
    rw [show Units.map (τ : S →* S) s = s⁻¹ from Units.ext hs, inv_zpow] at h1
    exact (congrArg (· * _) (congrArg Units.val h1)).trans (Units.inv_mul _)
  · intro φ φ' hφ hφV hφP hφ' γ hγ
    refine hκ.rootTwist_val (hw _) t s hφ hφV hφP (p := (0, 1)) ?_ fun a => ?_
    · exact Subtype.ext ((hγ _).trans (Eq.trans (by simp [simplexVertex]) (hγ _).symm))
    · refine (congrArg (fun z => h (c.proj z)) (hγ a)).trans ?_
      rw [complexTube, hφ', h.apply_symm_apply, one_mul]
      rfl

/-- **The deck transformation exchanges the thin tubes** about the curves of the two halves of the
sheets. -/
theorem RootCover.eventually_flip_thinCircle {ι : Type} [Finite ι] {n : ι → ℕ}
    {e : (Σ s : ι × Bool, Fin (n s.1)) → HandleModel → Z.carrier}
    (he : ∀ s b i, ∀ p ∈ wedge, ∀ᶠ q in 𝓝 ((p, 0) : HandleModel), ∀ A,
      ∀ hA : e ⟨(s, b), i⟩ q ∈ c.liftSet A, (c.deck A ⟨_, hA⟩ : Z.carrier) = e ⟨(s, !b), i⟩ q) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ i p, thinCircle r (curveTube e (sheetCurve false i)) p ∈ range c.incl →
      c.flip (thinCircle r (curveTube e (sheetCurve false i)) p) =
        thinCircle r (curveTube e (sheetCurve true i)) p := by
  have h1 : ∀ s i, ∀ p ∈ wedge, ∀ᶠ q in 𝓝 ((p, 0) : HandleModel),
      e ⟨(s, false), i⟩ q ∈ range c.incl → c.flip (e ⟨(s, false), i⟩ q) = e ⟨(s, true), i⟩ q :=
    fun s i p hp => (he s false i p hp).mono fun q hq hA => by
      rw [← image_univ] at hA
      exact (RootCover.flip_eq_deck ⟨_, hA⟩).trans (hq univ hA)
  refine eventually_all.2 fun i => eventually_forall_squash
    (P := fun q => curveTube e (sheetCurve false i) q ∈ range c.incl →
      c.flip (curveTube e (sheetCurve false i) q) = curveTube e (sheetCurve true i) q) fun θ => ?_
  rcases i with ⟨s, i⟩ | ⟨s, i⟩
  · exact (isPositive_firstModel.1 (0, θ)).contMDiffAt.continuousAt.eventually
      (by rw [firstTube_zero]; exact h1 s i (θ, 1) (.inr rfl))
  · exact (isPositive_secondModel.1 (0, θ)).contMDiffAt.continuousAt.eventually
      (by rw [secondTube_zero]; exact h1 s i (1, θ) (.inl rfl))

/-- **The parities of the curves of some sheets**, if the map has a lift to the double cover. -/
theorem sum_tubeParity_eq_zero_of_lift [ConnectedSpace Z.carrier] [ConnectedSpace M.carrier]
    (hZ : ∀ y : Z.carrier, ¬TurnBounds univ y) (hM : ∀ x : M.carrier, ¬TurnBounds univ x)
    {P V V₁ : Set N.carrier} (hP : IsClosed P) {u v : C(V, Circle)}
    {κ : SingularSimplex N.carrier 1 → ZMod 2} (hκ : IsTurnCochain P u v 1 κ)
    (hcv : ∀ x ∈ c.base, ∃ hx : h x ∈ V, c.value x = v ⟨h x, hx⟩) (hV₁ : IsOpen V₁)
    (hV₁c : h ⁻¹' V₁ ⊆ c.base) {F : C(M.carrier, N.carrier)} (L : c.Lift fun x => h.symm (F x))
    (hLV : L.support ⊆ h ⁻¹' V₁) (hF : ∀ x ∉ c.base, F x = h x) {ι : Type} [Fintype ι] {n : ι → ℕ}
    {φ : ι → CellModel 2 2 → N.carrier} {e : ∀ s, Fin (n s) → HandleModel → M.carrier}
    (hs : ∀ s, IsHandleSheet F (V₁ \ P) (φ s) (e s)) (hφ : ∀ s, range (φ s) ⊆ V₁)
    (hd : Pairwise fun s t => Disjoint (range (φ s)) (range (φ t)))
    (hW : ∀ q ∉ V₁ \ P, (∃ s, q ∈ range (φ s)) ∨ ∀ᶠ q' in 𝓝 q, ∃! x, F x = q') :
    ∑ s, ∑ i, tubeParity (firstTube (e s i)) * tubeParity (secondTube (e s i)) = 0 := by
  obtain ⟨S, _, _, _, _, t, s, τ, σ, ε, ht, hs₁, hσt, hσs, hττ, hσσ, hτσ, hε, hσ2, key⟩ :=
    exists_ring_forall_handleForm.{0, 0}
  have hS2 : ¬IsUnit (2 : S) := fun h => by
    have h1 := h.map ε
    rw [map_ofNat] at h1
    exact absurd h1 (by decide)
  let ψ := Ideal.Quotient.mk (Ideal.span {(2 : S)})
  have hψ2 : ψ 2 = 0 := Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton_self 2)
  have : Nontrivial (S ⧸ Ideal.span {(2 : S)}) :=
    Ideal.Quotient.nontrivial_iff.2 (mt Ideal.span_singleton_eq_top.1 hS2)
  have : CharP (S ⧸ Ideal.span {(2 : S)}) 2 :=
    CharTwo.of_one_ne_zero_of_two_eq_zero one_ne_zero ((map_ofNat ψ 2).symm.trans hψ2)
  have hV₁V : V₁ ⊆ V := fun y hy => by
    obtain ⟨h1, -⟩ := hcv (h.symm y) (hV₁c (by rwa [mem_preimage, h.apply_symm_apply]))
    rwa [h.apply_symm_apply] at h1
  have hφV : ∀ s p, h.symm (φ s p) ∈ h ⁻¹' V₁ := fun s p => by
    rw [mem_preimage, h.apply_symm_apply]
    exact hφ s (mem_range_self p)
  -- the sheets in the cover
  obtain ⟨φ', e', hs', hd', hφ', hde, hpar, hW'⟩ := L.exists_forall_isHandleSheet hF
    (hZ (Classical.arbitrary _)) (hM (Classical.arbitrary _)) hs hd (fun s p => hV₁c (hφV s p)) hW
  have hφQ : ∀ s p, φ' s p ∈ c.liftSet (h ⁻¹' V₁) := fun s p => by
    obtain ⟨⟨q, hq⟩, h1⟩ := hφ' s p
    rw [← hq, c.proj_incl] at h1
    rw [← hq, c.incl_mem_liftSet, h1]
    exact hφV _ p
  -- the system
  have hWQ : c.liftSet (h ⁻¹' (V₁ \ P)) ⊆ c.liftSet (h ⁻¹' V₁) := image_mono fun _ h => h.1
  obtain ⟨θ, η, D, hθ, hη, hDd, hDc, hDu, hθφ⟩ := hκ.exists_deckSystem hcv ψ (τ := (τ : S →+* S))
    (σ := (σ : S →+* S)) ht hs₁ hσt hσs hWQ
  have hθs := fun s => hθφ (hs (Prod.fst s)).isOpenEmbedding_complexTube
    (range_subset_iff.2 fun p => hV₁V (hφ _ ⟨_, rfl⟩)) (fun p => not_iff_not.1
      ((and_iff_right (hφ _ ⟨_, rfl⟩)).symm.trans ((hs (Prod.fst s)).complexTube_mem_iff p)))
    fun p => (hφ' s p).2
  have hb : ∀ k, Bijective (pushHomology η (L.map.restrictPreimage (c.liftSet (h ⁻¹' V₁))) k) := by
    obtain ⟨K, h0, h1, hK, hK'⟩ := L.exists_homotopy
    refine bijective_pushHomology_restrictPreimage (.refl _) ⟨K, h0, h1⟩ (fun t x => ?_) η
    by_cases hx : x ∈ c.liftSet L.support
    · have h2 : c.liftSet L.support ⊆ c.liftSet (h ⁻¹' V₁) := image_mono fun _ hq => hLV hq
      exact iff_of_true (h2 (hK' t x hx)) (h2 (h1 x ▸ hK' 1 x hx))
    · exact (hK t x hx).trans ((hK 1 x hx).symm.trans (h1 x)) ▸ Iff.rfl
  have hi : L.map ⁻¹' c.liftSet (h ⁻¹' (V₁ \ P)) ⊆ range c.incl :=
    (L.preimage_liftSet _).trans_subset (image_subset_range _ _)
  have hD : IsDeck D (τ : S →+* S) (s : S) (L.deck (h ⁻¹' (V₁ \ P))) c.flip :=
    ⟨hDc, hDu, fun u => Subtype.ext (RootCover.flip_flip _),
      hDd ▸ (L.restrictPreimage_comp_deck _).symm, fun _ => rfl,
      fun _ hu => RootCover.isLocalDiffeomorphAt_flip (hi hu),
      fun _ hu => RootCover.preservesAt_flip (hi hu)⟩
  -- the classes of the curves
  have hh : L.map.Homotopic (Homeomorph.refl Z.carrier : C(Z.carrier, Z.carrier)) := L.homotopic_id
  have hWo := c.isOpen_liftSet ((hV₁.sdiff hP).preimage h.continuous)
  have hQo := c.isOpen_liftSet (hV₁.preimage h.continuous)
  let e₁ : (Σ s : ι × Bool, Fin (n s.1)) → HandleModel → Z.carrier := fun i => e' i.1 i.2
  obtain ⟨r, ⟨A⟩, hr, hrd⟩ := ((eventually_nonempty_curveClasses (ψ := ψ) (e := e₁) hZ hh hs' hd'
    hφQ hW' hWo hQo hWQ hη hb Ideal.Quotient.mk_surjective Ideal.mk_ker two_ne_zero hθs ε).and
      ((eventually_isCurveTube_curveTube (e := e₁) hs').and
        (RootCover.eventually_flip_thinCircle (e := e₁) hde))).exists
  have hA : ∀ i q, L.deck (h ⁻¹' (V₁ \ P)) (A.turn (sheetCurve false i) q) =
      A.turn (sheetCurve true i) q := fun i q => by
    have h1 := A.coe_turn (sheetCurve false i) q
    refine Subtype.ext (Eq.trans ?_ (A.coe_turn (sheetCurve true i) q).symm)
    exact (congrArg c.flip h1).trans (hrd i _ (h1 ▸ hi (A.turn (sheetCurve false i) q).2))
  obtain ⟨B, hB⟩ := exists_handleForm hh hWo hs' hW' hττ hσσ hτσ (by rw [hs₁, Units.inv_mul]) hθ hθs
    hD Ideal.Quotient.mk_surjective Ideal.mk_ker hS2 hε A hA (top_le_span_kernelMapRing_of_deck hs'
      hd' hφQ hW' hWo hQo hWQ hη hb hψ2 (fun a => Ideal.Quotient.eq.2
        (Ideal.mem_span_singleton.2 (hσ2 a))) hD.comp_eq hr A hA)
  rw [← key B, Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun i _ => ?_
  rw [hB, hB]
  exact congrArg₂ _ (hpar (s, false) i).1.symm (hpar (s, false) i).2.symm

/-- **The double cover near a minimal cycle** on which a cup product of winding cochains is odd. -/
theorem exists_rootCover_of_isMinimalCycle (h : M.carrier ≃ₜ N.carrier)
    (hM : ∀ x : M.carrier, ¬TurnBounds univ x) {T : TriangulationB N.carrier}
    {z : T.Simplex 2 → ZMod 2} (hz : IsMinimalCycle (LinearMap.ker (incidence T).vecMulLinear) z)
    {V : Set N.carrier} (hV : IsOpen V) (hzV : cycleBody z ⊆ V) {u v : C(V, Circle)}
    (h1 : ∑ s, z s * cupTwo (windingOn u) (windingOn v) s.toSingular = 1) :
    ∃ (V₁ : Set N.carrier) (Z : ClosedFour) (c : RootCover M Z), IsOpen V₁ ∧ cycleBody z ⊆ V₁ ∧
      ConnectedSpace Z.carrier ∧ (∀ y : Z.carrier, ¬TurnBounds univ y) ∧ h ⁻¹' V₁ ⊆ c.base ∧
      ∀ x ∈ c.base, ∃ hx : h x ∈ V, c.value x = v ⟨h x, hx⟩ := by
  classical
  obtain ⟨V₁, hV₁, hV₁c, hzV₁, hV₁V⟩ := exists_isConnected_between (isClosed_cycleBody z).isCompact
    (isConnected_cycleBody (fun y => LinearMap.mem_ker) hz) hV hzV
  let w : M.carrier → Circle := fun x => if hx : h x ∈ V then v ⟨h x, hx⟩ else 1
  have hw : ∀ x (hx : h x ∈ V), w x = v ⟨h x, hx⟩ := fun x hx => dif_pos hx
  have hwc : ContinuousOn w (h ⁻¹' V) := continuousOn_iff_continuous_domRestrict.2 <|
    (v.continuous.comp ((h.continuous.comp continuous_subtype_val).subtype_mk fun x => x.2)).congr
      fun x => (hw x x.2).symm
  obtain ⟨Z, c, hZ, hKc, hcV, hcw, hT⟩ := exists_rootCover (hV.preimage h.continuous)
    (K := h ⁻¹' closure V₁) (fun x hx => hV₁V hx)
    (h.isCompact_preimage.2 isClosed_closure.isCompact) (h.isConnected_preimage.2 hV₁c.closure) hwc
    fun ⟨r, hr, hrw⟩ => not_exists_sqrt (LinearMap.mem_ker.1 hz.1) (hzV₁.trans subset_closure) hV₁V
      u v h1 ⟨r ∘ h.symm, hr.comp h.symm.continuous.continuousOn fun y hy => by
        rwa [mem_preimage, h.apply_symm_apply], fun y hy => by
        have h2 : h (h.symm y) ∈ closure V₁ := by rwa [h.apply_symm_apply]
        rw [comp_apply, hrw _ h2, hw _ (hV₁V h2)]
        exact congrArg v (Subtype.ext (h.apply_symm_apply y))⟩
  exact ⟨V₁, Z, c, hV₁, hzV₁, hZ, hT hM, (preimage_mono subset_closure).trans hKc,
    fun x hx => ⟨hcV hx, hcw ▸ hw x _⟩⟩

/-- **The lift of an interpolated map**, which is the homeomorphism `h` over `U`. -/
theorem RootCover.exists_lift (c : RootCover M Z) (h : M.carrier ≃ₜ N.carrier)
    {H : C(unitInterval × M.carrier, N.carrier)} (h0 : ∀ x, H (0, x) = h x) {U : Set N.carrier}
    (hU : IsOpen U) (hUc : h ⁻¹' Uᶜ ⊆ c.base) (hH : ∀ t x, H (t, x) ∈ U ↔ h x ∈ U)
    (hHU : ∀ t x, h x ∈ U → H (t, x) = h x) :
    ∃ L : c.Lift fun x => h.symm (H (1, x)), L.support = h ⁻¹' Uᶜ := by
  refine nonempty_lift (H := (h.symm : C(N.carrier, M.carrier)).comp H)
    (h.isCompact_preimage.2 hU.isClosed_compl.isCompact) hUc
    (fun x => (congrArg h.symm (h0 x)).trans (h.symm_apply_apply x))
    (fun t x hx => (congrArg h.symm (hHU t x (not_not.1 hx))).trans (h.symm_apply_apply x))
    fun t x hx => ?_
  show h (h.symm (H (t, x))) ∉ U
  rw [h.apply_symm_apply, hH]
  exact hx

/-- **Arf invariants on a minimal cycle** on which a cup product of winding cochains is odd.  Near a
homeomorphism, the Arf invariants of a standard map over the triangles of the cycle have the sum
zero. -/
theorem exists_dotProduct_eq_zero_of_odd {T : TriangulationB N.carrier}
    (hT : T.IsOfClass (𝓡∂ 4) ∞) (h : M.carrier ≃ₜ N.carrier)
    (hM : IsAdmissible ⟨M, ⟨h, h.continuous⟩⟩) {z : T.Simplex 2 → ZMod 2}
    (hz : IsMinimalCycle (LinearMap.ker (incidence T).vecMulLinear) z) {V : Set N.carrier}
    {u v : C(V, Circle)} {κ : SingularSimplex N.carrier 1 → ZMod 2}
    (hκ : IsTurnCochain (cycleBody z) u v 1 κ)
    (h1 : ∑ s, z s * cupTwo (windingOn u) (windingOn v) s.toSingular = 1) :
    ∃ O : Set (M.carrier × N.carrier), IsOpen O ∧ (∀ x, (x, h x) ∈ O) ∧
      ∀ G : C(M.carrier, N.carrier), (∀ x, (x, G x) ∈ O) → IsStandardOver G (skeleton T 2) →
        ∀ o : T.Simplex 2 → ZMod 2, (∀ s, HasArf G (T.simplex s.1) (o s)) → z ⬝ᵥ o = 0 := by
  have := hM.connectedSpace
  obtain ⟨V₁, Z, c, hV₁, hzV₁, hZ, hZt, hV₁c, hcv⟩ :=
    exists_rootCover_of_isMinimalCycle h hM.not_turnBounds hz hκ.isOpen hκ.subset h1
  obtain ⟨O, hO, hhO, H⟩ := exists_interpolate_homotopy (h : C(M.carrier, N.carrier))
    (isClosed_cycleBody z).isCompact hV₁ hzV₁
  refine ⟨O, hO, hhO, fun G hG hGs o ho => ?_⟩
  obtain ⟨-, H, U, U', h0, hU, hzU, hHG, hHG', hU', hVU', hHh, hHh'⟩ := H G hG
  have hUV : h ⁻¹' U'ᶜ ⊆ h ⁻¹' V₁ := preimage_mono (compl_subset_comm.1 hVU')
  obtain ⟨L, hL⟩ := c.exists_lift h h0 hU' (hUV.trans hV₁c) hHh hHh'
  obtain ⟨n, φ, e, hs, hφ, hd, hoe, hW⟩ := exists_sheetFamily (F := H.curry 1) hT hV₁ hzV₁ hGs ho hU
    hzU hHG hHG' hU' hVU' (hHh 1) (hHh' 1)
  have h2 : ∀ a b : ZMod 2, a * b = if a ≠ 0 then b else 0 := by decide
  rw [← sum_tubeParity_eq_zero_of_lift (F := H.curry 1) hZt hM.not_turnBounds (isClosed_cycleBody z)
    hκ hcv hV₁ hV₁c L (hL ▸ hUV) (fun x hx => hHh' 1 x (not_not.1 fun h => hx (hV₁c (hUV h)))) hs hφ
    hd hW, ← Finset.sum_congr rfl fun s _ => hoe s, dotProduct,
    Finset.sum_congr rfl fun s _ => h2 _ _, ← Finset.sum_filter]
  exact Finset.sum_subtype _ (by simp) _

end HandleCalculus.Gompf
