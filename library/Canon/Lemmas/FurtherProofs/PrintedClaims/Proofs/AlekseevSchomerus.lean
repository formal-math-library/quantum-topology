/-
The mapping class group on the truncated moduli algebra of a closed surface: the printed claim.
-/
import Canon.AGS.Representation.Proofs
import Canon.Lemmas.FurtherProofs.PrintedClaims.Proofs.AlekseevSchomerus.Curves
import Canon.Lemmas.FurtherProofs.PrintedClaims.Proofs.AlekseevSchomerus.GraphChange
import Canon.Lemmas.FurtherProofs.PrintedClaims.Proofs.AlekseevSchomerus.LevelModules
import Canon.Lemmas.FurtherProofs.PrintedClaims.Proofs.AlekseevSchomerus.Operators

/-!
# The mapping class group on the truncated moduli algebra

After Alekseev and Schomerus, the mapping classes of a closed surface act on its moduli algebra at a
root of unity by inner automorphisms, a Dehn twist by the inverse ribbon element over the holonomy
of its curve, and this gives the projective representation of Reshetikhin and Turaev.

The theorem here says all of this for isotopy classes of homeomorphisms, with the canonical
isomorphisms between the moduli algebras of the fat graphs on the surface and with the quantum group
written out: the braiding by the universal `R`-matrix, the twist, and the simple objects as the
irreducible tilting modules of nonzero quantum dimension.

## Main results

* `FurtherProofs.mappingClassGroup_acts_on_moduliAlgebra`: the claim.
-/

open QuantumGroup CategoryTheory CategoryTheory.Limits MonoidalCategory TensorCat
open scoped Manifold ContDiff
open DefectTQFT DefectTQFT.AGS FactorizationHomology

universe u

namespace FurtherProofs

open AlekseevSchomerus

/-- The theorem over a modular category, with the fat graphs, the holonomies and the mapping
classes as in `FurtherProofs.mappingClassGroup_acts_on_moduliAlgebra`. -/
theorem mappingClassGroup_acts_of_isModular {Q : Type 1} [Category.{0} Q] [Preadditive Q]
    [Linear ℂ Q] [MonoidalCategory Q] [BraidedCategory Q] [RightRigidCategory Q]
    [TensorCat.IsFusion ℂ Q] [HasFiniteBiproducts Q] [Finite (TensorCat.SimpleClass Q)]
    {θ : 𝟭 Q ≅ 𝟭 Q}
    (hθ : TensorCat.IsModular ℂ θ) (F : BraidedCategory.CoendAlgebra Q) :
    ∃ _ : ∀ X : Q, (tensorLeft X).IsLeftAdjoint, ∀ g : ℕ,
      let V := ReshetikhinTuraev.stateSpace ℂ Q g
      let L := _root_.AGS.graphAlgebra F g
      (∃ π : (𝟙_ Q ⟶ L.X) →ₗ[ℂ] Module.End ℂ V, IsModuliProjection ℂ θ F g Fin.elim0 π) ∧
      ∀ (𝔸 : Type u) [Ring 𝔸] [Algebra ℂ 𝔸] (π : (𝟙_ Q ⟶ L.X) →ₗ[ℂ] 𝔸),
        IsModuliProjection ℂ θ F g Fin.elim0 π →
        Nonempty (𝔸 ≃ₐ[ℂ] Module.End ℂ V) ∧
        ∀ (S : DGGPR.DecoratedSurface Q) (hS : S.marks = ∅),
          let X := S.surface.carrier
          let o := S.surface.orientation
          Surface.IsOfType X g 0 0 →
          let P := standardPattern g
          let W := FreeGroup (Fin (2 * g))
          let Graph := C(GluingPattern.Carrier.{0} P, X)
          let G : Set Graph := {e | ∃ (f : Surface.homeoGroup o (∅ : Set X)) (d : FatGraph P o),
            e = ((f : X ≃ₜ X) : C(X, X)).comp d.toMap}
          let Rewrites (e₁ e₂ : Graph) (ρ : MulAut W) : Prop :=
            ρ (boundaryWord g) = boundaryWord g ∧
            ∃ γ : Path (e₁ (basePoint P)) (e₂ (basePoint P)), ∀ a,
              FundamentalGroup.Concat.map e₂ rfl (graphClassHom P (ρ a)) =
                FundamentalGroup.Concat.basepointChange γ
                  (FundamentalGroup.Concat.map e₁ rfl (graphClassHom P a))
          G.Nonempty ∧
          ∃ ι : Graph → Graph → (𝔸 ≃ₐ[ℂ] 𝔸),
            (∀ e₁ ∈ G, ∀ e₂ ∈ G, (∃ ρ, Rewrites e₁ e₂ ρ) ∧ ∀ ρ, Rewrites e₁ e₂ ρ →
              ∃ φ : L ⟶ L, (∀ φ', FurtherTheory.AGS.IsMonodromyEndomorphism θ P F
                ρ.toMonoidHom φ' ↔ φ' = φ) ∧ ∀ x, ι e₁ e₂ (π x) = π (x ≫ φ.hom)) ∧
            (∀ e₁ ∈ G, ∀ e₂ ∈ G, ∀ e₃ ∈ G, ι e₁ e₃ = (ι e₁ e₂).trans (ι e₂ e₃)) ∧
            ∀ e ∈ G, ∃ α : Surface.HomeoMod o (∅ : Set X) →* (𝔸 ≃ₐ[ℂ] 𝔸),
              (∀ f : Surface.homeoGroup o (∅ : Set X),
                α (QuotientGroup.mk f) = ι (((f : X ≃ₜ X) : C(X, X)).comp e) e) ∧
              (∀ m, ∃ h : 𝔸ˣ, (∀ x, α m x = h * x * ↑h⁻¹) ∧
                ∀ h' : 𝔸ˣ, (∀ x, α m x = h' * x * ↑h'⁻¹) →
                  ∃ a : ℂ, a ≠ 0 ∧ (h' : 𝔸) = a • (h : 𝔸)) ∧
              (∀ (c : Set X) (t : Surface.HomeoMod o (∅ : Set X)),
                Surface.IsLeftDehnTwist o c t⁻¹ →
                (∃ w : W, IsSimpleLoopWord P w ∧ IsCurveWordAlong e c w) ∧
                ∀ w : W, IsSimpleLoopWord P w → IsCurveWordAlong e c w →
                  (w = 1 → α t = 1) ∧ (w ≠ 1 → ∃ x, (x = w ∨ x = w⁻¹) ∧
                    ∀ κ : 𝟭 Q ≅ 𝟭 Q, κ ≪≫ κ = θ.symm →
                      ∃ M, FurtherTheory.AGS.IsPathMonodromy κ P F x M ∧
                        ∃ h : 𝔸ˣ,
                          h = π (dehnTwistElement ℂ θ (_root_.AGS.Monodromy.scale κ 1 M)) ∧
                          ∀ y, α t y = h * y * ↑h⁻¹)) ∧
              ∀ Φ : 𝔸 ≃ₐ[ℂ] Module.End ℂ V,
                ∃ r : Surface.HomeoMod o (∅ : Set X) →* LinearEquiv.ProjGenLinGroup ℂ V,
                  (∀ m (h : 𝔸ˣ) (u : V ≃ₗ[ℂ] V), u.toLinearMap = Φ h →
                    (∀ x, α m x = h * x * ↑h⁻¹) → r m = QuotientGroup.mk u) ∧
                  ∀ D : ℂ, D ^ 2 = TensorCat.premodularDim ℂ θ →
                    Nonempty (RTTheory ℂ θ D) ∧
                    ∀ Z : RTTheory ℂ θ D,
                      ∃ R : Surface.HomeoMod o (∅ : Set X) →*
                          LinearEquiv.ProjGenLinGroup ℂ (Z.obj S),
                        (∀ R', (∀ (f : Surface.homeoGroup o (∅ : Set X))
                            (d : Surface.diffeoGroup o (∅ : Set X)), (f : X ≃ₜ X) = d →
                              R' (QuotientGroup.mk f) = quantumRepresentation Z.isGraphTQFT.1 S hS
                                (QuotientGroup.mk d)) ↔ R' = R) ∧
                        ∃ T : V ≃ₗ[ℂ] Z.obj S, ∀ m (u : V ≃ₗ[ℂ] V), r m = QuotientGroup.mk u →
                          R m = QuotientGroup.mk (T.symm ≪≫ₗ u ≪≫ₗ T) := by
  let _ : RigidCategory Q := BraidedCategory.rigidCategoryOfRightRigidCategory
  obtain ⟨hadj, hacts⟩ := DefectTQFT.AGS.acts_of_isModular hθ F
  have := hadj
  refine ⟨hadj, fun g => ⟨(hacts g).1, fun 𝔸 _ _ π hπ => ?_⟩⟩
  have hne := nonempty_algEquiv_end hπ
  refine ⟨hne, fun S hS hg => ?_⟩
  have := hg.connectedSpace
  -- the mapping classes on the operators of the states
  have hop := fun (Ψ : 𝔸 ≃ₐ[ℂ] Module.End ℂ (ReshetikhinTuraev.stateSpace ℂ Q g)) =>
    ((hacts g).2 _ (exists_moduliAction_comp hπ Ψ).choose S hS hg).2
  obtain ⟨Φ⟩ := id hne
  have hM : ∀ (d : FatGraph (standardPattern g) S.surface.orientation) τ
      (h : Rewrites d.toMap d.toMap τ), moduliAction hπ (closedElement τ h.1) = 1 := fun d τ h => by
    obtain ⟨-, α, -, hα, -⟩ := hop Φ d
    have h1 := (hα α).1 rfl 1 τ _ ((isLift_zero_iff hg d 1 τ).2 (rewrites_comp_iff.1 h))
      (isMonodromyEndomorphism_loopAction (F := F) (g := g) (m := 0) hθ (closedElement τ h.1).1)
    refine (moduliAction_eq_iff hπ _ _).2 fun x => Φ.injective ?_
    exact (AlgEquiv.congr_fun (map_one α) (Φ (π x))).symm.trans (h1 x)
  obtain ⟨ι, hι, hmul, hα⟩ := exists_canonical_action hg (moduliAction hπ) hM
  obtain ⟨d₀⟩ := FurtherTheory.FatGraph.exists_fatGraphEmbedding hg S.surface.orientation
  refine ⟨⟨d₀.toMap, 1, d₀, rfl⟩, ι, fun e₁ h₁ e₂ h₂ => ⟨exists_rewrites hg h₁ h₂, fun ρ h => ?_⟩,
    hmul, fun e he => ?_⟩
  · have h' := isMonodromyEndomorphism_loopAction (F := F) (g := g) (m := 0) hθ
      (closedElement ρ h.1).1
    refine ⟨(loopAction hθ F g 0 (closedElement ρ h.1).1).hom,
      fun φ' => ⟨fun h => h.unique h', fun h => h ▸ h'⟩, fun x => ?_⟩
    rw [hι e₁ h₁ e₂ h₂ ρ h, moduliAction_apply]
  obtain ⟨α, hα⟩ := hα e he
  obtain ⟨d, H⟩ := exists_fatGraph_homotopic hg he
  have hsurj : Function.Surjective (Surface.toHomeoMod S.surface.orientation) := fun m => by
    obtain ⟨f, rfl⟩ := QuotientGroup.mk_surjective m
    obtain ⟨f', hf', hff⟩ := Surface.exists_mem_diffeoGroup_isotopicThrough _ f.2
    exact ⟨QuotientGroup.mk ⟨f', hf'⟩, Surface.HomeoMod.mk_eq_mk_iff.2 hff.symm⟩
  -- a class acts on `𝔸` as it acts on the operators
  have hcompat : ∀ (Ψ : 𝔸 ≃ₐ[ℂ] Module.End ℂ (ReshetikhinTuraev.stateSpace ℂ Q g))
      (α' : Surface.Mod S.surface.orientation (∅ : Set S.surface.carrier) →*
        (Module.End ℂ (ReshetikhinTuraev.stateSpace ℂ Q g) ≃ₐ[ℂ]
          Module.End ℂ (ReshetikhinTuraev.stateSpace ℂ Q g)))
      (_ : ∀ f ρ φ, IsLift g 0 d f ρ → FurtherTheory.AGS.IsMonodromyEndomorphism θ
        (standardPattern g) F ρ.toMonoidHom φ → ∀ x,
          α' (QuotientGroup.mk f) (Ψ (π x)) = Ψ (π (x ≫ φ.hom))) m y,
      Ψ (α (Surface.toHomeoMod S.surface.orientation m) y) = α' m (Ψ y) := fun Ψ α' hα' m y => by
    obtain ⟨f, rfl⟩ := QuotientGroup.mk_surjective m
    obtain ⟨ρ, -, hρ⟩ := exists_isLift_mem_twistGroup hg d f
    have h1 : Rewrites (((f : S.surface.carrier ≃ₜ S.surface.carrier) :
        C(S.surface.carrier, S.surface.carrier)).comp e) e ρ := by
      have h := ((rewrites_of_homotopic H).comp _).trans
        ((rewrites_comp_iff.2 hρ).trans (rewrites_of_homotopic H.symm))
      rwa [mul_one, one_mul] at h
    have hf := Surface.diffeoGroup_le_homeoGroup ∅ f.2
    obtain ⟨-, -, _, _, -, -, ⟨hs, -⟩, -⟩ := id hπ
    obtain ⟨x, rfl⟩ := hs y
    rw [Surface.toHomeoMod_mk, hα, hι _ (comp_mem_topologicalGraphs ⟨f, hf⟩ he) _ he ρ h1,
      moduliAction_apply]
    exact (hα' f ρ _ ((isLift_zero_iff hg d f ρ).2 hρ) (isMonodromyEndomorphism_loopAction
      (F := F) (g := g) (m := 0) hθ (closedElement ρ hρ.1).1) x).symm
  refine ⟨α, hα, fun m => ?_, fun c t ht => ?_, fun Ψ => ?_⟩
  · -- the automorphisms are inner
    obtain ⟨m, rfl⟩ := hsurj m
    obtain ⟨-, α', r, hα', hr, hsc, -⟩ := hop Φ d
    obtain ⟨u, hu⟩ := QuotientGroup.mk_surjective (r m)
    obtain ⟨h, hh⟩ := exists_unit Φ u
    have hm : ∀ x, α (Surface.toHomeoMod _ m) x = h * x * ↑h⁻¹ := fun x => Φ.injective <| by
      rw [hcompat Φ α' ((hα' α').1 rfl), (hr m u).1 hu.symm, map_conj_unit Φ hh]
    refine ⟨h, hm, fun h' hm' => ?_⟩
    obtain ⟨u', hu'⟩ := exists_linearEquiv Φ h'
    obtain ⟨a, ha, hau⟩ := hsc u u' (LinearEquiv.ext fun x => by
      obtain ⟨y, rfl⟩ := Φ.surjective x
      rw [← map_conj_unit Φ hh, ← map_conj_unit Φ hu', ← hm, ← hm'])
    exact ⟨a, ha, Φ.injective (by rw [← hu', hau, hh, map_smul])⟩
  · -- the Dehn twists
    obtain ⟨k, m, hk, hm, rfl⟩ := exists_isDehnTwist_of_isLeftDehnTwist ht
    obtain ⟨-, α', r, hα', hr, -, htw, -⟩ := hop Φ d
    obtain ⟨⟨w, hw, hwc⟩, hall⟩ := htw _ _ hm
    refine ⟨⟨w, hw, ?_⟩, fun w hw hwc => ⟨?_, fun hw1 => ?_⟩⟩
    · have hk' : (ContinuousMap.id S.surface.carrier).Homotopic (k.symm : C(_, _)) := by
        have h1 := hk.comp (.refl (k.symm : C(S.surface.carrier, S.surface.carrier)))
        rw [ContinuousMap.id_comp, show (k : C(S.surface.carrier, S.surface.carrier)).comp
          (k.symm : C(S.surface.carrier, S.surface.carrier)) = .id _ from
          ContinuousMap.ext k.apply_symm_apply] at h1
        exact h1.symm
      have h2 := isCurveWordAlong_of_homotopic H.symm hk' hwc
      rwa [← Set.image_comp, show k.symm ∘ k = id from funext k.symm_apply_apply,
        Set.image_id] at h2
    · rintro rfl
      have h1 := (hall 1 hw (isCurveWordAlong_of_homotopic H hk hwc)).1 rfl
      refine AlgEquiv.ext fun y => Φ.injective ?_
      rw [hcompat Φ α' ((hα' α').1 rfl), (hr m 1).1 h1]
      rfl
    · obtain ⟨x, hx, hend, N, hN, u, hu, hru⟩ := exists_twistElement hθ S hS hg d
        (exists_moduliAction_comp hπ Φ).choose ((hα' α').1 rfl) hr hm hw
        (isCurveWordAlong_of_homotopic H hk hwc) hw1
      refine ⟨x, hx, fun κ hκ => ?_⟩
      obtain ⟨M, hM, htr⟩ :=
        FurtherTheory.AGS.exists_isPathMonodromy_characters hκ hθ.1.2 hend hN
      have hel : dehnTwistElement ℂ θ N =
          dehnTwistElement ℂ θ (_root_.AGS.Monodromy.scale κ 1 M) := by
        have htr' : ∀ I, _root_.AGS.quantumTrace θ N I =
            _root_.AGS.quantumTrace θ (_root_.AGS.Monodromy.scale κ 1 M) I := fun I => by
          rw [htr, _root_.AGS.quantumCharacter, hκ, Iso.symm_symm_eq]
        simp only [dehnTwistElement, characterProjection, htr']
      obtain ⟨h, hh⟩ := exists_unit Φ u
      refine ⟨M, hM, h, Φ.injective ?_, fun y => Φ.injective ?_⟩
      · rw [← hh, hu, hel]
        rfl
      · rw [hcompat Φ α' ((hα' α').1 rfl), (hr m u).1 hru, map_conj_unit Φ hh]
  · -- the projective representation
    obtain ⟨-, α', r, hα', hr, -, -, hRT⟩ := hop Ψ d
    have hex : ∀ m, ∃ p : LinearEquiv.ProjGenLinGroup ℂ (ReshetikhinTuraev.stateSpace ℂ Q g),
        ∀ u, p = QuotientGroup.mk u ↔ ∀ y, Ψ (α m y) = u.conj (Ψ y) := fun m => by
      obtain ⟨m, rfl⟩ := hsurj m
      exact ⟨r m, fun u => (hr m u).trans (Ψ.surjective.forall.trans
        (forall_congr' fun y => by rw [hcompat Ψ α' ((hα' α').1 rfl)]))⟩
    choose q hq using hex
    refine ⟨MonoidHom.mk' q fun m m' => ?_, fun m h u hu hm => (hq m u).2 fun y => by
      rw [hm, map_conj_unit Ψ hu], fun D hD => (hRT D hD).imp_right fun h Z => ?_⟩
    · obtain ⟨u, hu⟩ := QuotientGroup.mk_surjective (q m)
      obtain ⟨u', hu'⟩ := QuotientGroup.mk_surjective (q m')
      rw [← hu, ← hu', ← QuotientGroup.mk_mul]
      refine (hq _ _).2 fun y => ?_
      rw [map_mul, AlgEquiv.mul_apply, (hq m u).1 hu.symm, (hq m' u').1 hu'.symm]
      rfl
    · obtain ⟨T, hT⟩ := h Z
      have hT' : ∀ m u, q (Surface.toHomeoMod _ m) = QuotientGroup.mk u →
          quantumRepresentation Z.isGraphTQFT.1 S hS m =
            QuotientGroup.mk (T.symm ≪≫ₗ u ≪≫ₗ T) := fun m u hu =>
        hT m u ((hr m u).2 (Ψ.surjective.forall.2 fun y => by
          rw [← hcompat Ψ α' ((hα' α').1 rfl), (hq _ u).1 hu]))
      have hker : (Surface.toHomeoMod S.surface.orientation).ker ≤
          (quantumRepresentation Z.isGraphTQFT.1 S hS).ker := fun m hm => by
        refine (hT' m 1 ((hq _ 1).2 fun y => ?_)).trans ?_
        · rw [MonoidHom.mem_ker.1 hm, map_one]
          rfl
        · refine congrArg QuotientGroup.mk (LinearEquiv.ext fun v => ?_ : _ = (1 : _ ≃ₗ[ℂ] _))
          exact T.apply_symm_apply v
      let R := MonoidHom.liftOfSurjective _ hsurj ⟨_, hker⟩
      have hR : ∀ m, R (Surface.toHomeoMod _ m) = quantumRepresentation Z.isGraphTQFT.1 S hS m :=
        MonoidHom.liftOfRightInverse_comp_apply _ _ _ ⟨_, hker⟩
      refine ⟨R, fun R' => ⟨fun h => MonoidHom.ext fun m => ?_, ?_⟩, T, fun m u hu => ?_⟩
      · obtain ⟨m, rfl⟩ := hsurj m
        obtain ⟨d, rfl⟩ := QuotientGroup.mk_surjective m
        exact (h _ d rfl).trans (hR _).symm
      · rintro rfl f d hfd
        obtain rfl : f = ⟨d, Surface.diffeoGroup_le_homeoGroup ∅ d.2⟩ := Subtype.ext hfd
        exact hR (QuotientGroup.mk d)
      · obtain ⟨m, rfl⟩ := hsurj m
        exact (hR m).trans (hT' m u hu)

/-- **The mapping class group acts on the truncated moduli algebra of a closed surface.**

Let `C` be the Cartan datum of a simple Lie algebra with lacing number `m` and dual Coxeter number
`h`, let `k ≥ 1` and `q = s ^ C.index = exp (πi / (m (k + h)))`.  The tilting modules of the quantum
group at `q` have the braiding of the universal `R`-matrix and the twist of the ribbon element.
Modulo the negligible morphisms they form a modular category `Q`.  Its simple objects are the
irreducible tilting modules of nonzero quantum dimension, one for each weight in the alcove of
level `k`.

The moduli algebra `𝔸` of genus `g` is the part of the invariant elements of the loop algebra `L` on
which the holonomy around the vertex is trivial; `π` projects onto it.  It is isomorphic to the
algebra of operators on the space of states `V`.  Let `X` be a closed oriented surface of genus `g`
and `G` the set of the ciliated fat graphs on it with one vertex and the standard loops.

* The moduli algebras of two graphs have a canonical isomorphism `ι e₁ e₂`: it carries the
  holonomies of the loops of `e₁` to those of the same loops written in `e₂`, no matter how they are
  written.
* A homeomorphism `f` carries the graph `e` to `f ∘ e`.  Followed by the canonical isomorphism back
  to `e`, this gives an action `α` of the isotopy classes of orientation-preserving homeomorphisms.
* (i) Every class acts by conjugation with an invertible element of `𝔸`, unique up to a scalar.
* (ii) For the right-handed Dehn twist about a simple closed curve `c` this element is the inverse
  ribbon element on the holonomy of `c`.  On `V` the elements give a projective representation `r`.
* (iii) A linear isomorphism carries `r` to the representation `R` of Reshetikhin and Turaev, which
  a theory over `Q` gives for diffeomorphisms.

Route: `DefectTQFT.AGS.acts_of_isModular` treats the diffeomorphisms and one smooth graph, with the
route told at `DefectTQFT.AGS.mappingClassGroup_acts_on_moduliAlgebra_proved`.  The canonical
isomorphisms, which the source has from its construction of the moduli algebra for any graph, are
`FurtherProofs.AlekseevSchomerus.exists_canonical_action`, by the theorem of Dehn, Nielsen and
Baer.  The simple objects: `FurtherProofs.AlekseevSchomerus.irreducible_dim_ne_zero_iff`. -/
theorem mappingClassGroup_acts_on_moduliAlgebra {I : Type} [Fintype I] [DecidableEq I]
    (C : CartanDatum I) (hC : C.IsSimple) (k : ℕ) (hk : 1 ≤ k) (s : ℂˣ)
    (hs : (s : ℂ) = Complex.exp (Real.pi * Complex.I /
      (C.lacingNumber * (k + C.dualCoxeterNumber) * C.index)))
    (w₀ : List I) (hw : C.IsLongestWord w₀) :
    haveI : Fact C.IsFiniteType := ⟨hC.1⟩
    ∃ (_ : Fact (∀ M, Tilting.isTilting C (s ^ C.index) M → Tilting.isTilting C (s ^ C.index) Mᘁ))
      (_ : (Tilting.isTilting C (s ^ C.index)).IsMonoidal)
      (_ : BraidedCategory (Tilting.isTilting C (s ^ C.index)).FullSubcategory)
      (θ : 𝟭 (Tilting.isTilting C (s ^ C.index)).FullSubcategory ≅
        𝟭 (Tilting.isTilting C (s ^ C.index)).FullSubcategory),
      -- the universal `R`-matrix and the ribbon element
      (∀ (X Y : (Tilting.isTilting C (s ^ C.index)).FullSubcategory) (t : (X.obj ⊗ Y.obj).V),
        (β_ X Y).hom.hom t = RestrictedUq.braiding C s X.obj.ρ Y.obj.ρ w₀ t) ∧
      (∀ (X : (Tilting.isTilting C (s ^ C.index)).FullSubcategory) (v : X.obj.V),
        (θ.hom.app X).hom v = RestrictedUq.twist C s X.obj.ρ w₀ v) ∧
      -- the irreducible modules of nonzero quantum dimension
      (∀ T : (Tilting.isTilting C (s ^ C.index)).FullSubcategory,
        (Nontrivial T.obj.V ∧ (∀ U : Submodule ℂ T.obj.V, (∀ a, ∀ v ∈ U, T.obj.ρ a v ∈ U) →
            U = ⊥ ∨ U = ⊤) ∧ PivotalCategoryB.dim T ≠ 0) ↔
          ∃ x ∈ C.levelWeights k, Tilting.IsIndecomposableTilting C (s ^ C.index) x T.obj) ∧
      -- the truncation is modular, with these modules as its simple objects
      let N := TensorIdeal.negligible ℂ (Tilting.isTilting C (s ^ C.index)).FullSubcategory
      let Q := N.Quotient
      let θQ := TensorIdeal.Quotient.natIsoId N θ
      ∃ (_ : TensorCat.IsFusion ℂ Q) (_ : HasFiniteBiproducts Q)
        (_ : Finite (TensorCat.SimpleClass Q)),
      TensorCat.IsModular ℂ θQ ∧
      (∃ e : C.levelWeights k ≃ TensorCat.SimpleClass Q, ∀ x : C.levelWeights k,
        ∃ T : (Tilting.isTilting C (s ^ C.index)).FullSubcategory,
          Tilting.IsIndecomposableTilting C (s ^ C.index) (x : I → ℤ) T.obj ∧
            Nonempty ((e x).out ≅ N.quotientMonoidalFunctor.1.obj T)) ∧
      (∃ κ : 𝟭 Q ≅ 𝟭 Q, κ ≪≫ κ = θQ.symm) ∧
      Nonempty (BraidedCategory.CoendAlgebra Q) ∧
      ∀ F : BraidedCategory.CoendAlgebra Q,
        ∃ _ : ∀ X : Q, (tensorLeft X).IsLeftAdjoint, ∀ g : ℕ,
          -- the moduli algebra
          let V := ReshetikhinTuraev.stateSpace ℂ Q g
          let L := _root_.AGS.graphAlgebra F g
          (∃ π : (𝟙_ Q ⟶ L.X) →ₗ[ℂ] Module.End ℂ V, IsModuliProjection ℂ θQ F g Fin.elim0 π) ∧
          ∀ (𝔸 : Type u) [Ring 𝔸] [Algebra ℂ 𝔸] (π : (𝟙_ Q ⟶ L.X) →ₗ[ℂ] 𝔸),
            IsModuliProjection ℂ θQ F g Fin.elim0 π →
            Nonempty (𝔸 ≃ₐ[ℂ] Module.End ℂ V) ∧
            ∀ (S : DGGPR.DecoratedSurface Q) (hS : S.marks = ∅),
              let X := S.surface.carrier
              let o := S.surface.orientation
              Surface.IsOfType X g 0 0 →
              -- the fat graphs, and the loops of one written in those of another
              let P := standardPattern g
              let W := FreeGroup (Fin (2 * g))
              let Graph := C(GluingPattern.Carrier.{0} P, X)
              let G : Set Graph := {e | ∃ (f : Surface.homeoGroup o (∅ : Set X)) (d : FatGraph P o),
                e = ((f : X ≃ₜ X) : C(X, X)).comp d.toMap}
              let Rewrites (e₁ e₂ : Graph) (ρ : MulAut W) : Prop :=
                ρ (boundaryWord g) = boundaryWord g ∧
                ∃ γ : Path (e₁ (basePoint P)) (e₂ (basePoint P)), ∀ a,
                  FundamentalGroup.Concat.map e₂ rfl (graphClassHom P (ρ a)) =
                    FundamentalGroup.Concat.basepointChange γ
                      (FundamentalGroup.Concat.map e₁ rfl (graphClassHom P a))
              G.Nonempty ∧
              -- the canonical isomorphisms
              ∃ ι : Graph → Graph → (𝔸 ≃ₐ[ℂ] 𝔸),
                (∀ e₁ ∈ G, ∀ e₂ ∈ G, (∃ ρ, Rewrites e₁ e₂ ρ) ∧ ∀ ρ, Rewrites e₁ e₂ ρ →
                  ∃ φ : L ⟶ L, (∀ φ', FurtherTheory.AGS.IsMonodromyEndomorphism θQ P F
                    ρ.toMonoidHom φ' ↔ φ' = φ) ∧ ∀ x, ι e₁ e₂ (π x) = π (x ≫ φ.hom)) ∧
                (∀ e₁ ∈ G, ∀ e₂ ∈ G, ∀ e₃ ∈ G, ι e₁ e₃ = (ι e₁ e₂).trans (ι e₂ e₃)) ∧
                -- the action of the mapping classes
                ∀ e ∈ G, ∃ α : Surface.HomeoMod o (∅ : Set X) →* (𝔸 ≃ₐ[ℂ] 𝔸),
                  (∀ f : Surface.homeoGroup o (∅ : Set X),
                    α (QuotientGroup.mk f) = ι (((f : X ≃ₜ X) : C(X, X)).comp e) e) ∧
                  -- (i)
                  (∀ m, ∃ h : 𝔸ˣ, (∀ x, α m x = h * x * ↑h⁻¹) ∧
                    ∀ h' : 𝔸ˣ, (∀ x, α m x = h' * x * ↑h'⁻¹) →
                      ∃ a : ℂ, a ≠ 0 ∧ (h' : 𝔸) = a • (h : 𝔸)) ∧
                  -- (ii)
                  (∀ (c : Set X) (t : Surface.HomeoMod o (∅ : Set X)),
                    Surface.IsLeftDehnTwist o c t⁻¹ →
                    (∃ w : W, IsSimpleLoopWord P w ∧ IsCurveWordAlong e c w) ∧
                    ∀ w : W, IsSimpleLoopWord P w → IsCurveWordAlong e c w →
                      (w = 1 → α t = 1) ∧ (w ≠ 1 → ∃ x, (x = w ∨ x = w⁻¹) ∧
                        ∀ κ : 𝟭 Q ≅ 𝟭 Q, κ ≪≫ κ = θQ.symm →
                          ∃ M, FurtherTheory.AGS.IsPathMonodromy κ P F x M ∧
                            ∃ h : 𝔸ˣ,
                              h = π (dehnTwistElement ℂ θQ (_root_.AGS.Monodromy.scale κ 1 M)) ∧
                              ∀ y, α t y = h * y * ↑h⁻¹)) ∧
                  ∀ Φ : 𝔸 ≃ₐ[ℂ] Module.End ℂ V,
                    ∃ r : Surface.HomeoMod o (∅ : Set X) →* LinearEquiv.ProjGenLinGroup ℂ V,
                      (∀ m (h : 𝔸ˣ) (u : V ≃ₗ[ℂ] V), u.toLinearMap = Φ h →
                        (∀ x, α m x = h * x * ↑h⁻¹) → r m = QuotientGroup.mk u) ∧
                      -- (iii)
                      ∀ D : ℂ, D ^ 2 = TensorCat.premodularDim ℂ θQ →
                        Nonempty (RTTheory ℂ θQ D) ∧
                        ∀ Z : RTTheory ℂ θQ D,
                          ∃ R : Surface.HomeoMod o (∅ : Set X) →*
                              LinearEquiv.ProjGenLinGroup ℂ (Z.obj S),
                            (∀ R', (∀ (f : Surface.homeoGroup o (∅ : Set X))
                                (d : Surface.diffeoGroup o (∅ : Set X)), (f : X ≃ₜ X) = d →
                                R' (QuotientGroup.mk f) = quantumRepresentation Z.isGraphTQFT.1 S hS
                                  (QuotientGroup.mk d)) ↔ R' = R) ∧
                            ∃ T : V ≃ₗ[ℂ] Z.obj S, ∀ m (u : V ≃ₗ[ℂ] V), r m = QuotientGroup.mk u →
                              R m = QuotientGroup.mk (T.symm ≪≫ₗ u ≪≫ₗ T) := by
  have : Fact C.IsFiniteType := ⟨hC.1⟩
  exact (_root_.AGS.exists_modular_levelCategory C hC k hk s hs w₀ hw).imp fun hD h =>
    h.imp fun hM h => h.imp fun br h => h.imp fun θ h =>
      ⟨h.1, h.2.1, irreducible_dim_ne_zero_iff C hC k s hs, h.2.2.imp fun hfus h =>
        h.imp fun hbip h => h.imp fun hfin h => ⟨h.1, h.2, _root_.AGS.exists_sqrt_natIso ℂ _,
          _root_.AGS.nonempty_coendAlgebra_of_isFusion ℂ, mappingClassGroup_acts_of_isModular h.1⟩⟩

end FurtherProofs
