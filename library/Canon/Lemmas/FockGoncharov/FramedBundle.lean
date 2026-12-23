/-
Framed local systems as principal bundles with flat sections of the bundle of flags.
-/
import Canon.FockGoncharov.HigherTeichmuller.FramedLocalSystem
import Canon.Lemmas.Topology.LocalSystemTransport

/-!
# Framed local systems as bundles

Fock and Goncharov define a framed `G`-local system on a surface as a `G`-local system `L`, a
principal `G`-bundle with a flat connection, together with a flat section of `L/B` near the
punctures, for a Borel subgroup `B`.  Here `FockGoncharov.FramedBundle` is this notion for
`G = PGL_m(K)`, and it is compared with `FockGoncharov.FramedLocalSystem`, which consists of the
parallel transport of `L` and of the flags of the section, read in a point of every fibre.

## Main results

* `FockGoncharov.FramedBundle.exists_isReading`: every framed bundle is read as a framed local
  system.
* `FockGoncharov.FramedBundle.exists_framedBundle`: every framed local system is a reading of a
  framed bundle.
* `FockGoncharov.FramedBundle.IsReading.isIsomorphic_iff`: isomorphic ones correspond.
* `FockGoncharov.FramedBundle.isReading_surface`: the three together, on a surface.
-/

open scoped MatrixGroups
open CategoryTheory Filter Topology Matrix MulOpposite unitInterval HigherTeichmuller

namespace FockGoncharov

universe u v

/-- The subgroup `B` of `PGL_m(K)` represented by the upper triangular matrices. -/
def borelPGL (K : Type v) [Field K] (m : ℕ) : Subgroup PGL(m, K) :=
  (borelUpper m K).map ProjGenLinGroup.mk

section Flags

variable {K : Type v} [Field K] {m : ℕ}

/-- Two translates of the standard flag agree when their elements agree modulo `B`. -/
theorem smul_one_eq_iff (g h : PGL(m, K)) :
    g • ((1 : GL (Fin m) K) : Flag K m) = h • ((1 : GL (Fin m) K) : Flag K m) ↔
      g⁻¹ * h ∈ borelPGL K m := by
  obtain ⟨A, rfl⟩ := ProjGenLinGroup.mk_surjective g
  obtain ⟨A', rfl⟩ := ProjGenLinGroup.mk_surjective h
  have e : ∀ A : GL (Fin m) K, ProjGenLinGroup.mk A • ((1 : GL (Fin m) K) : Flag K m) =
      (A : Flag K m) := fun A => congrArg _ (mul_one A)
  rw [e, e, QuotientGroup.eq, ← map_inv, ← map_mul]
  refine ⟨fun h => ⟨_, h, rfl⟩, fun ⟨b, hb, h⟩ => ?_⟩
  obtain ⟨u, hu⟩ := ProjGenLinGroup.mk_eq_mk_iff.1 h
  rw [← hu]
  exact (borelUpper m K).mul_mem hb (blockTriangular_diagonal _)

/-- Every flag is a translate of the standard one. -/
theorem exists_smul_one_eq (F : Flag K m) :
    ∃ g : PGL(m, K), F = g • ((1 : GL (Fin m) K) : Flag K m) := by
  induction F using QuotientGroup.induction_on with
  | H A => exact ⟨ProjGenLinGroup.mk A, congrArg _ (mul_one A).symm⟩

variable {X : Type u} [TopologicalSpace X] (Q : Topology.LocalSystem PGL(m, K) X)

/-- The bundle of flags `Q/B` of a `PGL_m(K)`-local system `Q`. -/
abbrev FlagBundle : Type _ :=
  MulAction.orbitRel.Quotient (borelPGL K m).op Q.TotalSpace

/-- The class in `Q/B` of a point of the local system `Q`. -/
def flagClass (e : Q.TotalSpace) : FlagBundle Q :=
  Quotient.mk _ e

variable {Q}

/-- Two points have one class when they differ by an element of `B`. -/
theorem flagClass_eq_iff (e e' : Q.TotalSpace) :
    flagClass Q e = flagClass Q e' ↔ ∃ b ∈ borelPGL K m, op b • e' = e :=
  Quotient.eq.trans ⟨fun ⟨b, hb⟩ => ⟨_, b.2, hb⟩, fun ⟨b, hb, h⟩ => ⟨⟨op b, hb⟩, h⟩⟩

/-- The classes of two translates of a point agree when the translates of the standard flag do. -/
theorem flagClass_smul_eq_iff (e : Q.TotalSpace) (g h : PGL(m, K)) :
    flagClass Q (op g • e) = flagClass Q (op h • e) ↔
      g • ((1 : GL (Fin m) K) : Flag K m) = h • ((1 : GL (Fin m) K) : Flag K m) := by
  have := Q.isQuotientCoveringMap_proj.isCancelSMul
  rw [eq_comm (a := g • _), smul_one_eq_iff, flagClass_eq_iff]
  refine ⟨fun ⟨b, hb, e⟩ => ?_, fun hb => ⟨_, hb, ?_⟩⟩
  · rw [← mul_smul, ← op_mul] at e
    rwa [← op_injective (IsCancelSMul.right_cancel _ _ _ e), inv_mul_cancel_left]
  · rw [← mul_smul, ← op_mul, mul_inv_cancel_left]

/-- A section of the bundle of flags which is continuous on the open set `U` and at one point is
the class of a translate is so near that point. -/
theorem eventually_eq_flagClass {s : X → FlagBundle Q} {U : Set X} (hU : IsOpen U)
    (hc : ContinuousOn s U) (hs : ∀ z ∈ U, ∃ e, flagClass Q e = s z ∧ Q.proj e = z)
    {e₀ : Q.TotalSpace} (he₀ : Q.proj e₀ ∈ U) {g : PGL(m, K)}
    (hg : s (Q.proj e₀) = flagClass Q (op g • e₀)) :
    ∀ᶠ e in 𝓝 e₀, s (Q.proj e) = flagClass Q (op g • e) := by
  have hp := Q.isQuotientCoveringMap_proj
  have := hp.toContinuousConstSMul
  have : ContinuousConstSMul (borelPGL K m).op Q.TotalSpace :=
    ⟨fun b => continuous_const_smul (b : PGL(m, K)ᵐᵒᵖ)⟩
  obtain ⟨W, hW, hd⟩ := hp.disjoint e₀
  have hopen : IsOpenMap fun e => flagClass Q (op g • e) :=
    isOpenMap_quotient_mk'_mul.comp (Homeomorph.smul (op g)).isOpenMap
  have hcont : ContinuousAt (fun e => s (Q.proj e)) e₀ :=
    ContinuousAt.comp (f := Q.proj) (hc.continuousAt (hU.mem_nhds he₀)) hp.continuous.continuousAt
  filter_upwards [hcont (hg ▸ hopen.image_mem_nhds hW), hW,
    (hU.preimage hp.continuous).mem_nhds he₀] with e h2 h3 h4
  obtain ⟨w, hw, hwe⟩ := h2
  obtain ⟨e', he', hpe⟩ := hs _ h4
  obtain ⟨b, -, hb⟩ := (flagClass_eq_iff _ _).1 (he'.trans hwe.symm)
  have hpw : Q.proj w = Q.proj e := by
    rw [← hpe, ← hb, hp.map_smul, hp.map_smul]
  obtain ⟨h, hh⟩ := hp.apply_eq_iff_mem_orbit.1 hpw
  obtain rfl := hd h ⟨w, ⟨e, h3, hh⟩, hw⟩
  exact hwe.symm.trans (congrArg (fun x => flagClass Q (op g • x)) (hh.symm.trans (one_smul _ e)))

/-- A section over a set is at each of its points the class of a translate of a given point of the
fibre. -/
theorem exists_eq_flagClass_smul {s : X → FlagBundle Q} {z : X}
    (hs : ∃ e, flagClass Q e = s z ∧ Q.proj e = z) {e : Q.TotalSpace} (he : Q.proj e = z) :
    ∃ g : PGL(m, K), s z = flagClass Q (op g • e) := by
  obtain ⟨e', he', hz⟩ := hs
  obtain ⟨g, hg⟩ := Q.isQuotientCoveringMap_proj.apply_eq_iff_mem_orbit.1 (hz.trans he.symm)
  exact ⟨g.unop, he'.symm.trans (congrArg _ hg.symm)⟩

/-- A section of the bundle of flags which is continuous on the open set `U` is the class of one
translate along a path of the total space over `U`. -/
theorem eq_flagClass_of_path {s : X → FlagBundle Q} {U : Set X} (hU : IsOpen U)
    (hc : ContinuousOn s U) (hs : ∀ z ∈ U, ∃ e, flagClass Q e = s z ∧ Q.proj e = z)
    (Γ : C(I, Q.TotalSpace)) (hΓ : ∀ t, Q.proj (Γ t) ∈ U) {g : PGL(m, K)}
    (hg : s (Q.proj (Γ 0)) = flagClass Q (op g • Γ 0)) (t : I) :
    s (Q.proj (Γ t)) = flagClass Q (op g • Γ t) := by
  have key : IsClopen {t | s (Q.proj (Γ t)) = flagClass Q (op g • Γ t)} := by
    refine ⟨⟨isOpen_iff_mem_nhds.2 fun t ht => ?_⟩, isOpen_iff_mem_nhds.2 fun t ht =>
      Γ.continuous.continuousAt (eventually_eq_flagClass hU hc hs (hΓ t) ht)⟩
    obtain ⟨g', hg'⟩ := exists_eq_flagClass_smul (hs _ (hΓ t)) rfl
    filter_upwards [Γ.continuous.continuousAt (eventually_eq_flagClass hU hc hs (hΓ t) hg')]
      with t' ht' h'
    exact ht (hg'.trans ((flagClass_smul_eq_iff _ _ _).2
      ((flagClass_smul_eq_iff _ _ _).1 (ht'.symm.trans h'))))
  exact (key.eq_univ ⟨0, hg⟩).ge (Set.mem_univ t)

end Flags

/-- A **framed local system as a bundle** on the punctured surface `M ∖ P`: a `PGL_m(K)`-local
system `L` and, for each puncture, a flat section of `L/B` over a punctured neighbourhood of it.
The group being discrete, the flat sections are the continuous ones. -/
structure FramedBundle (K : Type v) [Field K] (m : ℕ) {M : Type u} [TopologicalSpace M]
    (P : Finset M) where
  /-- The local system. -/
  localSystem : Topology.LocalSystem PGL(m, K) ↥((P : Set M)ᶜ)
  /-- The section near a puncture. -/
  framing : P → ↥((P : Set M)ᶜ) → FlagBundle localSystem
  /-- On a neighbourhood of the puncture it is a continuous section. -/
  isFlat : ∀ p : P, ∃ U : Set M, IsOpen U ∧ (p : M) ∈ U ∧
    ContinuousOn (framing p) (Subtype.val ⁻¹' U) ∧ ∀ z : ↥((P : Set M)ᶜ), (z : M) ∈ U →
      ∃ e, flagClass localSystem e = framing p z ∧ localSystem.proj e = z

namespace FramedBundle

variable {K : Type v} [Field K] {m : ℕ} {M : Type u} [TopologicalSpace M] {P : Finset M}

/-- An **isomorphism** of framed bundles: an isomorphism of the local systems that carries the
section of the first near each puncture to that of the second. -/
def IsIsomorphism (E E' : FramedBundle K m P)
    (φ : E.localSystem.TotalSpace ≃ₜ E'.localSystem.TotalSpace) : Prop :=
  (∀ e, E'.localSystem.proj (φ e) = E.localSystem.proj e) ∧
    (∀ (g : PGL(m, K)ᵐᵒᵖ) e, φ (g • e) = g • φ e) ∧
      ∀ p : P, ∀ᶠ z in comap Subtype.val (𝓝 (p : M)), ∀ e,
        flagClass _ e = E.framing p z → flagClass _ (φ e) = E'.framing p z

/-- The framed local system `L` is a **reading** of the framed bundle `E` in a point `S x` of
every fibre: its transport is the parallel transport of `E`, and where its flag is `g F`, for the
standard flag `F`, the section is the class of `S z · g`. -/
structure IsReading (E : FramedBundle K m P) (S : ∀ x, E.localSystem.proj ⁻¹' {x})
    (L : FramedLocalSystem K m P) : Prop where
  /-- The transport is the parallel transport. -/
  isTransport : E.localSystem.IsTransport S L.localSystem
  /-- The flags near a puncture stand for the section. -/
  framing_eq : ∀ p : P, ∀ᶠ z in comap Subtype.val (𝓝 (p : M)), ∀ g : PGL(m, K),
    L.flag p z = g • ((1 : GL (Fin m) K) : Flag K m) →
      E.framing p z = flagClass _ (op g • (S z : E.localSystem.TotalSpace))

/-- Every framed bundle is read as a framed local system, in any points of the fibres. -/
theorem exists_isReading (E : FramedBundle K m P) (S : ∀ x, E.localSystem.proj ⁻¹' {x}) :
    ∃ L : FramedLocalSystem K m P, E.IsReading S L := by
  have cov := E.localSystem.isQuotientCoveringMap_proj.isCoveringMap
  obtain ⟨ρ, hρ, -⟩ := E.localSystem.existsUnique_isTransport S
  have hF : ∀ (p : P) (z : ↥((P : Set M)ᶜ)), ∃ F : Flag K m, ∀ g : PGL(m, K),
      E.framing p z = flagClass _ (op g • (S z : E.localSystem.TotalSpace)) →
        F = g • ((1 : GL (Fin m) K) : Flag K m) := fun p z => by
    by_cases h : ∃ g : PGL(m, K),
      E.framing p z = flagClass _ (op g • (S z : E.localSystem.TotalSpace))
    · obtain ⟨g, hg⟩ := h
      exact ⟨_, fun g' hg' => (flagClass_smul_eq_iff _ g g').1 (hg.symm.trans hg')⟩
    · exact ⟨(1 : GL (Fin m) K), fun g hg => (h ⟨g, hg⟩).elim⟩
  choose F hF using hF
  refine ⟨⟨ρ, F, fun p => ?_⟩, hρ, fun p => ?_⟩
  · obtain ⟨U, hU, hpU, hc, hs⟩ := E.isFlat p
    refine ⟨U, hU.mem_nhds hpU, fun x y γ hγ => ?_⟩
    obtain ⟨g, hg⟩ := exists_eq_flagClass_smul (hs x (by simpa using hγ 0)) (S x).2
    have h0 : (γ : C(I, ↥((P : Set M)ᶜ))) 0 = E.localSystem.proj (S x) := by
      simpa using (S x).2.symm
    have hl : ∀ t, E.localSystem.proj (cov.liftPath γ (S x) h0 t) = γ t := fun t =>
      congr_fun (cov.liftPath_lifts γ (S x) h0) t
    have h1 := eq_flagClass_of_path (hU.preimage continuous_subtype_val) hc hs
      (cov.liftPath γ (S x) h0) (fun t => by rw [hl]; exact hγ t) (g := g)
      (by rw [hl, cov.liftPath_zero, γ.source]; exact hg) 1
    rw [hl, γ.target, hρ γ _ hl (cov.liftPath_zero γ (S x) h0), ← mul_smul, ← op_mul] at h1
    rw [hF p x g hg, hF p y _ h1, mul_smul]
    rfl
  · obtain ⟨U, hU, hpU, hc, hs⟩ := E.isFlat p
    filter_upwards [preimage_mem_comap (hU.mem_nhds hpU)] with z hz g hg
    obtain ⟨g', hg'⟩ := exists_eq_flagClass_smul (hs z hz) (S z).2
    exact hg'.trans ((flagClass_smul_eq_iff _ _ _).2 ((hF p z g' hg').symm.trans hg))

/-- On a locally path-connected and semilocally simply connected punctured space, as every
punctured surface is, each framed local system is a reading of a framed bundle. -/
theorem exists_framedBundle [LocallyPathConnectedSpace ↥((P : Set M)ᶜ)]
    (hM : SemilocallySimplyConnected ↥((P : Set M)ᶜ)) (L : FramedLocalSystem K m P) :
    ∃ (E : FramedBundle K m P) (S : ∀ x, E.localSystem.proj ⁻¹' {x}), E.IsReading S L := by
  obtain ⟨Q, S, hS⟩ := Topology.LocalSystem.exists_isTransport hM L.localSystem
  have hp := Q.isQuotientCoveringMap_proj
  have := hp.toContinuousConstSMul
  choose g hg using fun (p : P) z => exists_smul_one_eq (L.flag p z)
  refine ⟨⟨Q, fun p z => flagClass Q (op (g p z) • (S z : Q.TotalSpace)), fun p => ?_⟩, S, hS,
    fun p => .of_forall fun z h hh => (flagClass_smul_eq_iff _ _ _).2 ((hg p z).symm.trans hh)⟩
  obtain ⟨U, hU, hflat⟩ := L.flag_flat p
  refine ⟨interior U, isOpen_interior, mem_interior_iff_mem_nhds.2 hU, ?_,
    fun z hz => ⟨_, rfl, (hp.map_smul _).trans (S z).2⟩⟩
  refine fun z₀ hz₀ => ContinuousAt.continuousWithinAt ?_
  obtain ⟨f, ha, hf⟩ := hp.isCoveringMap.isLocalHomeomorph (S z₀)
  have hfz : f (S z₀) = z₀ := (congr_fun hf _).symm.trans (S z₀).2
  have hz : z₀ ∈ f.target := hfz ▸ f.map_source ha
  have hzS : f.symm z₀ = S z₀ := (congrArg f.symm hfz).symm.trans (f.left_inv ha)
  have hO : IsOpen (f.target ∩ Subtype.val ⁻¹' interior U) :=
    f.open_target.inter (isOpen_interior.preimage continuous_subtype_val)
  have hc : ContinuousAt (fun y => flagClass Q (op (g p z₀) • f.symm y)) z₀ :=
    (continuous_quotient_mk'.comp (continuous_const_smul (op (g p z₀)))).continuousAt.comp
      (f.continuousAt_symm hz)
  refine hc.congr ?_
  filter_upwards [(hO.pathComponentIn z₀).mem_nhds (mem_pathComponentIn_self ⟨hz, hz₀⟩)] with y hy
  obtain ⟨γ, hγ⟩ : JoinedIn _ z₀ y := hy
  have h1 := hS γ ⟨fun t => f.symm (γ t), f.continuousOn_symm.comp_continuous γ.continuous
    fun t => (hγ t).1⟩ (fun t => (congr_fun hf _).trans (f.right_inv (hγ t).1))
    ((congrArg f.symm γ.source).trans hzS)
  have h2 : f.symm y = op (transport L.localSystem γ) • (S y : Q.TotalSpace) :=
    (congrArg f.symm γ.target).symm.trans h1
  rw [h2, ← mul_smul, ← op_mul, flagClass_smul_eq_iff, mul_smul, ← hg, ← hg]
  exact (hflat z₀ y γ fun t => interior_subset (hγ t).2).symm

/-- Isomorphic framed bundles are those with isomorphic readings. -/
theorem IsReading.isIsomorphic_iff [LocallyPathConnectedSpace ↥((P : Set M)ᶜ)]
    {E E' : FramedBundle K m P} {S : ∀ x, E.localSystem.proj ⁻¹' {x}}
    {S' : ∀ x, E'.localSystem.proj ⁻¹' {x}} {L L' : FramedLocalSystem K m P}
    (h : E.IsReading S L) (h' : E'.IsReading S' L') :
    (∃ φ, E.IsIsomorphism E' φ) ↔ L.IsIsomorphic L' := by
  have hp' := E'.localSystem.isQuotientCoveringMap_proj
  refine ⟨fun ⟨φ, hφp, hφG, hφf⟩ => ?_, fun ⟨η, hη, hηf⟩ => ?_⟩
  · have hk : ∀ x, ∃ k : PGL(m, K), φ (S x) = op k • (S' x : E'.localSystem.TotalSpace) :=
      fun x => by
        obtain ⟨g, hg⟩ := hp'.apply_eq_iff_mem_orbit.1
          ((hφp (S x)).trans ((S x).2.trans (S' x).2.symm))
        exact ⟨g.unop, hg.symm⟩
    choose η hη using hk
    refine ⟨η, (h.isTransport.exists_homeomorph_iff h'.isTransport η).1 ⟨φ, hφp, hφG, hη⟩,
      fun p => ?_⟩
    filter_upwards [h.framing_eq p, h'.framing_eq p, hφf p] with z h1 h2 h3
    obtain ⟨g, hg⟩ := exists_smul_one_eq (L.flag p z)
    obtain ⟨g', hg'⟩ := exists_smul_one_eq (L'.flag p z)
    have h4 := h3 _ (h1 g hg).symm
    rw [hφG, hη, h2 g' hg', ← mul_smul, ← op_mul, flagClass_smul_eq_iff] at h4
    rw [hg, hg', ← mul_smul, h4]
  · obtain ⟨φ, hφp, hφG, hφS⟩ := (h.isTransport.exists_homeomorph_iff h'.isTransport η).2 hη
    refine ⟨φ, hφp, hφG, fun p => ?_⟩
    filter_upwards [h.framing_eq p, h'.framing_eq p, hηf p] with z h1 h2 h3 e he
    obtain ⟨g, hg⟩ := exists_smul_one_eq (L.flag p z)
    rw [h1 g hg] at he
    obtain ⟨b, hb, rfl⟩ := (flagClass_eq_iff _ _).1 he
    rw [h2 (η z * g) (by rw [h3, hg, mul_smul]), flagClass_eq_iff]
    exact ⟨b, hb, by rw [hφG, hφG, hφS, op_mul, mul_smul]⟩

/-- On a surface with punctures the framed bundles are the same as the framed local systems, up to
isomorphism: each framed bundle has a reading in any points of its fibres, each framed local system
is a reading, and isomorphic framed bundles are those with isomorphic readings. -/
theorem isReading_surface [T1Space M] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) M] :
    (∀ (E : FramedBundle K m P) (S : ∀ x, E.localSystem.proj ⁻¹' {x}), ∃ L, E.IsReading S L) ∧
      (∀ L : FramedLocalSystem K m P, ∃ (E : FramedBundle K m P)
        (S : ∀ x, E.localSystem.proj ⁻¹' {x}), E.IsReading S L) ∧
        ∀ (E E' : FramedBundle K m P) (S : ∀ x, E.localSystem.proj ⁻¹' {x})
          (S' : ∀ x, E'.localSystem.proj ⁻¹' {x}) (L L' : FramedLocalSystem K m P),
          E.IsReading S L → E'.IsReading S' L' →
            ((∃ φ, E.IsIsomorphism E' φ) ↔ L.IsIsomorphic L') := by
  let U : TopologicalSpace.Opens M := ⟨(P : Set M)ᶜ, P.finite_toSet.isClosed.isOpen_compl⟩
  have : LocallyPathConnectedSpace U :=
    ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 2)) U
  have hM : SemilocallySimplyConnected U :=
    ChartedSpace.semilocallySimplyConnected (EuclideanSpace ℝ (Fin 2)) U
  exact ⟨exists_isReading, exists_framedBundle (P := P) hM,
    fun E E' S S' L L' h h' => h.isIsomorphic_iff h'⟩

end FramedBundle

end FockGoncharov
