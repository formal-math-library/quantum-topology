/-
Flat connections on a surface less a point with central holonomy round the point.
-/
import Canon.Lemmas.Gauge.FlatHolonomy.ModuliHomeomorph
import Canon.Lemmas.Gauge.SimpleGroup
import Canon.Lemmas.Geometry.Manifold.QuasiHamiltonian.ModuliHomeomorph
import Canon.Lemmas.Manifold.CompressiblePuncture
import Canon.Lemmas.Surface.PunctureOrientation
import Canon.QuantumRep.SUn.MappingClassRep

/-!
# Flat connections with central holonomy round a puncture

On a closed oriented surface less a point the flat connections with a given central holonomy round
the point are, up to gauge equivalence, the representations of the central extension of the surface
group with this value at the central generator, up to conjugation.

## Main results

* `FlatConnection.exists_homeomorph_centralHolonomy`: for any compact Lie group.
* `FlatConnection.exists_homeomorph_specialUnitaryModuli`: the moduli space of flat
  `SU(n)`-connections with holonomy `exp(2πid/n)`.
-/

open CharacterVariety (HomConj)
open Surface Surface.PunctureMarking TopologicalSpace Topology
open scoped Manifold ContDiff commutatorElement

noncomputable section

universe w

namespace FlatConnection

section Group

attribute [local instance] Goldman.homTopology Goldman.homConjTopology

variable {S : Type*} [TopologicalSpace S] {p : S} {q : ({p}ᶜ : Set S)} {g : ℕ}
  {μ : PuncturedExtension p q ≃* SurfaceGroupExtension g} {G : Type*} [Group G]
  {z : Subgroup.center G}

/-- The homomorphism of the fundamental group of the punctured surface that a representation of the
extension of the surface group gives through a marking `μ`. -/
def markedHolonomy (μ : PuncturedExtension p q ≃* SurfaceGroupExtension g)
    (ρ : centralHolonomyVariety g G z) : FundamentalGroup.Concat ({p}ᶜ : Set S) q →* G :=
  ((PresentedGroup.toGroup ρ.2.1).comp μ.toMonoidHom).comp (QuotientGroup.mk' _)

/-- Conjugating the representation conjugates the homomorphism. -/
theorem markedHolonomy_smul (k : G) (ρ : centralHolonomyVariety g G z) :
    markedHolonomy μ (ConjAct.toConjAct k • ρ) =
      (MulAut.conj k).toMonoidHom.comp (markedHolonomy μ ρ) := by
  have h : PresentedGroup.toGroup (ConjAct.toConjAct k • ρ).2.1 =
      (MulAut.conj k).toMonoidHom.comp (PresentedGroup.toGroup ρ.2.1) :=
    PresentedGroup.ext fun o => by
      rw [PresentedGroup.toGroup.of, MonoidHom.comp_apply, PresentedGroup.toGroup.of]
      rfl
  rw [markedHolonomy, h]
  rfl

/-- The representation is determined by its homomorphism. -/
theorem injective_markedHolonomy : Function.Injective
    (markedHolonomy μ : centralHolonomyVariety g G z → _) := fun ρ ρ' h =>
  Subtype.ext <| funext fun o => by
    obtain ⟨x, hx⟩ := (μ.surjective.comp (QuotientGroup.mk'_surjective _)) (PresentedGroup.of o)
    have h' : PresentedGroup.toGroup ρ.2.1 ((μ ∘ QuotientGroup.mk' _) x) =
      PresentedGroup.toGroup ρ'.2.1 ((μ ∘ QuotientGroup.mk' _) x) := DFunLike.congr_fun h x
    rwa [hx, PresentedGroup.toGroup.of, PresentedGroup.toGroup.of] at h'

/-- The homomorphisms given by representations are those with the value `z` at the loop `ℓ` round
the puncture. -/
theorem exists_markedHolonomy_eq {ℓ : FundamentalGroup.Concat ({p}ᶜ : Set S) q}
    (hℓ : punctureKernel p q = Subgroup.normalClosure {ℓ})
    (hμ : μ (QuotientGroup.mk ℓ) = SurfaceGroupExtension.centre g)
    (φ : FundamentalGroup.Concat ({p}ᶜ : Set S) q →* G) :
    (∃ ρ : centralHolonomyVariety g G z, markedHolonomy μ ρ = φ) ↔ φ ℓ = z := by
  constructor
  · rintro ⟨ρ, rfl⟩
    show PresentedGroup.toGroup ρ.2.1 (μ (QuotientGroup.mk ℓ)) = z
    rw [hμ, SurfaceGroupExtension.centre, PresentedGroup.toGroup.of]
    exact ρ.2.2
  · intro h
    have hN : punctureKernel p q ≤ (Subgroup.center G).comap φ := by
      rw [hℓ]
      refine Subgroup.normalClosure_le_normal (Set.singleton_subset_iff.2 ?_)
      show φ ℓ ∈ Subgroup.center G
      exact h ▸ z.2
    have hk : ⁅⊤, punctureKernel p q⁆ ≤ φ.ker := Subgroup.commutator_le.2 fun a _ b hb => by
      rw [MonoidHom.mem_ker, map_commutatorElement, commutatorElement_eq_one_iff_mul_comm]
      exact Subgroup.mem_center_iff.1 (hN hb) _
    let ψ : SurfaceGroupExtension g →* G := (QuotientGroup.lift _ φ hk).comp μ.symm.toMonoidHom
    have hψ : ∀ x, ψ (μ (QuotientGroup.mk x)) = φ x := fun x =>
      congrArg (QuotientGroup.lift _ φ hk) (μ.symm_apply_apply _)
    have hψl : FreeGroup.lift (fun o => ψ (PresentedGroup.of o)) = ψ.comp (PresentedGroup.mk _) :=
      FreeGroup.ext_hom _ _ fun o => by
        rw [FreeGroup.lift_apply_of]
        rfl
    have hr : ∀ r ∈ surfaceExtensionRels g,
        FreeGroup.lift (fun o => ψ (PresentedGroup.of o)) r = 1 := fun r hr => by
      rw [hψl, MonoidHom.comp_apply, PresentedGroup.one_of_mem hr, map_one]
    have hψr : PresentedGroup.toGroup hr = ψ :=
      PresentedGroup.ext fun o => PresentedGroup.toGroup.of hr
    refine ⟨⟨_, hr, ?_⟩, MonoidHom.ext fun x => (DFunLike.congr_fun hψr _).trans (hψ x)⟩
    rw [← h, ← hψ, hμ]
    rfl

variable [TopologicalSpace G] [IsTopologicalGroup G]

/-- The topology of the representations is that of their homomorphisms. -/
theorem isInducing_markedHolonomy :
    IsInducing (markedHolonomy μ : centralHolonomyVariety g G z → _) := by
  have hF : Continuous (markedHolonomy μ : centralHolonomyVariety g G z → _) := by
    refine continuous_induced_rng.2 (continuous_pi fun γ => ?_)
    show Continuous fun ρ : centralHolonomyVariety g G z =>
      PresentedGroup.toGroup ρ.2.1 (μ (QuotientGroup.mk γ))
    obtain ⟨w, hw⟩ := PresentedGroup.mk_surjective _ (μ (QuotientGroup.mk γ))
    rw [← hw]
    clear hw
    show Continuous fun ρ : centralHolonomyVariety g G z => FreeGroup.lift ρ.1 w
    induction w using FreeGroup.induction_on with
    | C1 => simpa only [map_one] using continuous_const
    | of i =>
      simp only [FreeGroup.lift_apply_of]
      exact (continuous_apply i).comp continuous_subtype_val
    | inv_of i hi => exact hi.inv.congr fun ρ => (map_inv _ _).symm
    | mul x y hx hy => exact (hx.mul hy).congr fun ρ => (map_mul _ _ _).symm
  choose γ hγ using fun o =>
    (μ.surjective.comp (QuotientGroup.mk'_surjective _)) (PresentedGroup.of o)
  refine .of_comp hF (g := fun (φ : _ →* G) o => φ (γ o)) ?_ ?_
  · exact continuous_pi fun o => (continuous_apply (γ o)).comp continuous_induced_dom
  · have h : (fun (φ : _ →* G) o => φ (γ o)) ∘ markedHolonomy μ =
        (Subtype.val : centralHolonomyVariety g G z → _) := funext fun ρ => funext fun o => by
      show PresentedGroup.toGroup ρ.2.1 ((μ ∘ QuotientGroup.mk' _) (γ o)) = _
      rw [hγ, PresentedGroup.toGroup.of]
    rw [h]
    exact .subtypeVal

/-- The conjugacy classes of representations of the extension are those of the homomorphisms with
the value `z` at the loop `ℓ` round the puncture. -/
theorem exists_homeomorph_markedHolonomy {ℓ : FundamentalGroup.Concat ({p}ᶜ : Set S) q}
    (hℓ : punctureKernel p q = Subgroup.normalClosure {ℓ})
    (hμ : μ (QuotientGroup.mk ℓ) = SurfaceGroupExtension.centre g) :
    ∃ e : MulAction.orbitRel.Quotient (ConjAct G) (centralHolonomyVariety g G z) ≃ₜ
        {c : HomConj (FundamentalGroup.Concat ({p}ᶜ : Set S) q) G //
          ∃ φ, HomConj.mk φ = c ∧ φ ℓ = z},
      ∀ ρ, (e (Quotient.mk'' ρ)).1 = HomConj.mk (markedHolonomy μ ρ) := by
  let f : centralHolonomyVariety g G z → {c : HomConj _ G // ∃ φ, HomConj.mk φ = c ∧ φ ℓ = z} :=
    fun ρ => ⟨HomConj.mk (markedHolonomy μ ρ), _, rfl,
      (exists_markedHolonomy_eq hℓ hμ _).1 ⟨ρ, rfl⟩⟩
  have hf : Continuous f := by
    refine Continuous.subtype_mk ?_ _
    exact continuous_coinduced_rng.comp (isInducing_markedHolonomy (μ := μ)).continuous
  have hfo : IsOpenMap f := by
    intro U hU
    obtain ⟨W, hW, rfl⟩ := (isInducing_markedHolonomy (μ := μ)).isOpen_iff.1 hU
    convert (Goldman.isOpenMap_homConjMk W hW).preimage continuous_subtype_val using 1
    ext ⟨c, φ, hφ, hφℓ⟩
    refine ⟨fun ⟨ρ, hρ, h⟩ => ⟨_, hρ, congrArg Subtype.val h⟩, fun ⟨ψ, hψ, h⟩ => ?_⟩
    obtain ⟨k, rfl⟩ := Quotient.exact (hφ.trans h.symm)
    obtain ⟨ρ, rfl⟩ := (exists_markedHolonomy_eq hℓ hμ φ).2 hφℓ
    exact ⟨ConjAct.toConjAct k • ρ, by rwa [Set.mem_preimage, markedHolonomy_smul], Subtype.ext (by
      show HomConj.mk _ = c
      rw [markedHolonomy_smul]
      exact h)⟩
  have hrel : ∀ ρ ρ', MulAction.orbitRel (ConjAct G) _ ρ ρ' ↔ f ρ = f ρ' := by
    refine fun ρ ρ' => ⟨?_, fun h => ?_⟩
    · rintro ⟨k, rfl⟩
      exact Subtype.ext (Quotient.sound ⟨ConjAct.ofConjAct k, markedHolonomy_smul _ ρ'⟩ :
        HomConj.mk (markedHolonomy μ ρ') = HomConj.mk _).symm
    · obtain ⟨k, hk⟩ := Quotient.exact (congrArg Subtype.val h.symm)
      exact ⟨ConjAct.toConjAct k,
        injective_markedHolonomy ((markedHolonomy_smul k ρ').trans hk.symm)⟩
  let e : MulAction.orbitRel.Quotient (ConjAct G) (centralHolonomyVariety g G z) ≃ _ :=
    .ofBijective (Quotient.lift f fun ρ ρ' h => (hrel ρ ρ').1 h) ⟨fun a b => by
      obtain ⟨ρ, rfl⟩ := Quotient.exists_rep a
      obtain ⟨ρ', rfl⟩ := Quotient.exists_rep b
      exact fun h => Quotient.sound ((hrel ρ ρ').2 h), fun ⟨c, φ, hφ, hφℓ⟩ => by
      obtain ⟨ρ, rfl⟩ := (exists_markedHolonomy_eq hℓ hμ φ).2 hφℓ
      exact ⟨Quotient.mk'' ρ, Subtype.ext hφ⟩⟩
  refine ⟨e.toHomeomorphOfContinuousOpen (hf.quotient_lift _) fun U hU => ?_, fun ρ => rfl⟩
  convert hfo (Quotient.mk'' ⁻¹' U) (hU.preimage continuous_quotient_mk') using 1
  exact (congrArg (e '' ·) (Set.image_preimage_eq U Quotient.mk''_surjective)).symm.trans
    (Set.image_image _ _ _)

end Group

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {S : Type} [TopologicalSpace S] [T2Space S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  [IsManifold (𝓡 2) ∞ S] {g : ℕ} (Sg : Surface.ClosedOriented S g) {p : S} {q : ({p}ᶜ : Set S)}
  {μ : PuncturedExtension p q ≃* SurfaceGroupExtension g}
  (hμ : QuantumRep.SUn.MarkingPreservesOrientation Sg.orientation μ)
  {D : EuclideanSpace ℝ (Fin 2) → S} (hD : IsOpenEmbedding D) (h0 : D 0 = p)
  (ho : (Manifold.Orientation.euclidean 2).PreservesAt Sg.orientation D 0)
  {c : C(Circle, ({p}ᶜ : Set S))} (hc : ∀ t, (c t : S) = D (circlePlane t)) (δ : Path (c 1) q)

include hμ hD h0 ho hc

/-- The flat connections on a closed oriented surface less the point `p` with central holonomy `z`
along a positive circle `c` round `p`, up to gauge equivalence, form a space homeomorphic to the
conjugacy classes of representations of the extension of the surface group with the value `z` at
the central generator. -/
theorem exists_homeomorph_centralHolonomy {G : Type w} [TopologicalSpace G] [ChartedSpace H G]
    [Group G] [LieGroup I ∞ G] [T2Space G] [CompactSpace G] (z : Subgroup.center G) :
    ∃ e : {A : GaugeModuli.{w} (𝓡 2) I G (⟨{p}ᶜ, isOpen_compl_singleton⟩ : Opens S) //
        ∃ φ, A.HasHolonomy q φ ∧ φ (loopClass c δ) = z} ≃ₜ
          MulAction.orbitRel.Quotient (ConjAct G) (centralHolonomyVariety g G z),
      ∀ A ρ, e A = Quotient.mk'' ρ ↔ A.1.HasHolonomy q (markedHolonomy μ ρ) := by
  set U : Opens S := ⟨{p}ᶜ, isOpen_compl_singleton⟩
  have := Sg.isOfType.compactSpace
  have : PathConnectedSpace ({p}ᶜ : Set S) :=
    (Sg.isOfType.compl_of_closed (Set.finite_singleton p)).pathConnectedSpace
  have : ConnectedSpace U := inferInstanceAs (ConnectedSpace ({p}ᶜ : Set S))
  have : IsTopologicalGroup G := topologicalGroup_of_lieGroup I ∞
  have : SecondCountableTopology S :=
    ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin 2)) S
  have : LocallyCompactSpace U := ChartedSpace.locallyCompactSpace (EuclideanSpace ℝ (Fin 2)) U
  have : SigmaCompactSpace U := sigmaCompactSpace_of_locallyCompact_secondCountable
  let _ := Goldman.homConjTopology (FundamentalGroup.Concat ({p}ᶜ : Set S) q) G
  obtain ⟨e₁, h₁⟩ := GaugeModuli.exists_homeomorph_homConj.{w} (IM := 𝓡 2) (I := I) (G := G)
    (M := U) q
  obtain ⟨D', c', δ', hD', h0', ho', hc', hμ'⟩ := hμ
  obtain ⟨e₂, h₂⟩ := exists_homeomorph_markedHolonomy (μ := μ) (z := z)
    (punctureKernel_eq_normalClosure hD h0 c hc δ)
    ((congrArg μ (mk_loopClass_eq_of_preservesAt hD h0 ho hD' h0' ho' hc hc' δ δ')).trans hμ')
  refine ⟨(e₁.symm.subtype fun A => exists_congr fun φ => and_congr_left'
    ((h₁ A φ).trans e₁.eq_symm_apply.symm)).trans e₂.symm, fun A ρ => ?_⟩
  rw [Homeomorph.trans_apply, e₂.symm_apply_eq, Subtype.ext_iff, h₂, h₁, eq_comm,
    ← e₁.eq_symm_apply]
  rfl

/-- **The moduli space of flat `SU(n)`-connections on a punctured surface.**  Let `c` run once round
the point `p` of a closed oriented surface, in the positive direction.  The flat `SU(n)`-connections
off `p` with holonomy `exp(2πid/n)` along `c`, up to gauge equivalence, form a space homeomorphic to
`SpecialUnitaryModuli g n d`.  The class of a representation corresponds to the connections whose
holonomy it is, read through a marking `μ` that preserves the orientation. -/
theorem exists_homeomorph_specialUnitaryModuli {n : ℕ} (d : ZMod n)
    [ChartedSpace H (Matrix.specialUnitaryGroup (Fin n) ℂ)]
    [LieGroup I ∞ (Matrix.specialUnitaryGroup (Fin n) ℂ)] :
    ∃ e : {A : GaugeModuli.{0} (𝓡 2) I (Matrix.specialUnitaryGroup (Fin n) ℂ)
        (⟨{p}ᶜ, isOpen_compl_singleton⟩ : Opens S) //
          ∃ φ, A.HasHolonomy q φ ∧ φ (loopClass c δ) = specialUnitaryCentre n d} ≃ₜ
            SpecialUnitaryModuli g n d,
      ∀ A ρ, e A = Quotient.mk'' ρ ↔ A.1.HasHolonomy q (markedHolonomy μ ρ) :=
  have : CompactSpace (Matrix.specialUnitaryGroup (Fin n) ℂ) :=
    isCompact_iff_compactSpace.1 Gauge.isCompact_specialUnitaryGroup
  exists_homeomorph_centralHolonomy Sg hμ hD h0 ho hc δ (specialUnitaryCentre n d)

end FlatConnection
