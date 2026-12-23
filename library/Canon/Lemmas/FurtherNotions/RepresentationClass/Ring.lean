/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.KTheory.FHT.OriginClass
import Canon.Lemmas.KTheory.FHT.PointRestrict
import Canon.Lemmas.FurtherNotions.RepresentationClass.Splitting

/-!
# The twisted group of a point is the representation ring

A splitting of a twisting of a point under a compact group identifies the twisted `K`-group with
the representation ring of the group.  The classes of a representation are the images of its
products with the characters of the group; for a simply connected group there is one.

## Main results

* `FurtherNotions.RepresentationClass.exists_addEquiv_of_splitting`: the isomorphism with the
  representation ring, for every compact group.
* `FurtherNotions.RepresentationClass.exists_addEquiv`: the one of a simply connected group.
-/

noncomputable section

open KTheory CompactOperatorBundle

namespace FurtherNotions.RepresentationClass

/-- Over the group itself every class in the representation ring is twisted. -/
theorem twistedClasses_id {G : Type*} [Group G] [TopologicalSpace G] :
    twistedClasses (MonoidHom.id G) (fun _ => 1) = ⊤ := by
  refine eq_top_iff.2 fun x _ => ?_
  have h : ∀ P : EquivariantIdempotent (1 : G →* (ℂ →ₐ[ℂ] ℂ)),
      equivariantK0.of P ∈ twistedClasses (MonoidHom.id G) (fun _ => 1) := fun P => by
    rw [← idemClass_matrix P]
    exact idemClass_mem_twistedClasses P.continuous_rep (fun k hk => by
      rw [show k = 1 from hk, map_one, one_smul]) _ _
  obtain ⟨P, Q, rfl⟩ := exists_eq_of_sub_of x
  exact sub_mem (h P) (h Q)

variable {G Z H Q : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [T2Space G] [TopologicalSpace Z] [Unique Z] [MulAction G Z] [ContinuousSMul G Z]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [Nontrivial H]
  [TopologicalSpace Q] [MulAction G Q] {σ : CompactOperatorBundle G Z H Q} {p : Q}
  {π : G →* unitary (H →L[ℂ] H)}

/-- The elements of the extension of a frame that a splitting gives. -/
def splittingHom (hπ : ∀ g, g • p = σ.act p (π g)) : G →* σ.FrameExtension p :=
  MonoidHom.codRestrict ((MonoidHom.id G).prod π) (σ.frameSubgroup p) hπ

omit [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [Unique Z] in
/-- The elements depend continuously on the group. -/
theorem continuous_splittingHom (hπc : ∀ v : H, Continuous fun g => (π g : H →L[ℂ] H) v)
    (hπ : ∀ g, g • p = σ.act p (π g)) : Continuous (splittingHom hπ) :=
  continuous_induced_rng.2 (continuous_id.prodMk (continuous_pi hπc))

omit [T2Space G] in
/-- Over a point with a splitting the sections are the compact operators with the conjugation by
the splitting. -/
theorem isCompactOperatorModel_of_splitting
    (hπc : ∀ v : H, Continuous fun g => (π g : H →L[ℂ] H) v) (hπ : ∀ g, g • p = σ.act p (π g)) :
    IsCompactOperatorModel σ.sectionsAction (MonoidHom.id G) (fun _ => 1)
      ((σ.frameRep p).comp (splittingHom hπ)) (σ.frameEval p) where
  continuous_proj := continuous_id
  surjective_proj := Function.surjective_id
  continuous_rep := hπc
  isometry_rep g := σ.norm_frameRep_apply p (splittingHom hπ g)
  twisted_rep k hk := by rw [show k = 1 from hk, map_one, one_smul]
  norm_map := σ.norm_frameEval p
  isCompactOperator := σ.isCompactOperator_frameEval p
  exists_eq _ hT := σ.exists_frameEval_eq p hT
  conj g f := by
    rw [MonoidHom.comp_apply, MonoidHom.comp_apply, map_inv (splittingHom hπ)]
    exact (σ.isCompactOperatorModel p).conj (splittingHom hπ g) f

/-- For a splitting the twisted group of a point is the representation ring of a compact group, and
the class of a representation for this splitting is its image there. -/
theorem exists_addEquiv_isClassFor
    (hπc : ∀ v : H, Continuous fun g => (π g : H →L[ℂ] H) v) (hπ : ∀ g, g • p = σ.act p (π g)) :
    ∃ Φ : equivariantK0 (1 : G →* (ℂ →ₐ[ℂ] ℂ)) ≃+ σ.twistedK,
      ∀ {k : ℕ} (V : G →* Matrix (Fin k) (Fin k) ℂ) (hV : Continuous V)
        (c : equivariantK0 σ.action), IsClassFor σ p π V c ↔
          c = Φ (equivariantK0.of (EquivariantIdempotent.ofRep 1 V hV)) := by
  have hM := isCompactOperatorModel_of_splitting hπc hπ
  let E : twistedClasses (MonoidHom.id G) (fun _ => 1) ≃+ equivariantK0 (1 : G →* (ℂ →ₐ[ℂ] ℂ)) :=
    (AddEquiv.addSubgroupCongr twistedClasses_id).trans AddSubgroup.topEquiv
  let Ψ : σ.sectionsAction.k0 ≃+ equivariantK0 (1 : G →* (ℂ →ₐ[ℂ] ℂ)) := hM.k0Equiv.trans E
  have hid : (σ.sectionsAction.comap (MonoidHom.id G) continuous_id).IsEquivariant σ.sectionsAction
      (NonUnitalAlgHom.id ℂ σ.Sections) := fun _ _ => rfl
  have hres : ∀ x : σ.sectionsAction.k0, ∀ g, equivariantK0.character g (Ψ x) =
      equivariantK0.character (splittingHom hπ g) ((σ.isCompactOperatorModel p).k0Equiv x :
        equivariantK0 (1 : σ.FrameExtension p →* (ℂ →ₐ[ℂ] ℂ))) := fun x g => by
    have h := (σ.isCompactOperatorModel p).k0Equiv_k0Map_k0Restrict hM continuous_id
      (continuous_splittingHom hπc hπ) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) hid x
    rw [σ.sectionsAction.k0Map_k0Restrict_id hid (fun _ => rfl)] at h
    rw [← equivariantK0.character_restrictMap (continuous_splittingHom hπc hπ), ← h]
    rfl
  have hclass : ∀ {k : ℕ} (V : G →* Matrix (Fin k) (Fin k) ℂ) (hV : Continuous V)
      (c : equivariantK0 σ.action), IsClassFor σ p π V c → c = (Ψ.symm.trans σ.twistedKEquiv)
        (equivariantK0.of (EquivariantIdempotent.ofRep 1 V hV)) := fun {k} V hV c hc => by
    obtain ⟨e, T, he, rfl, hT, hr, hVT⟩ := hc
    have hk : equivariantK0.of e ∈ σ.sectionsAction.k0 :=
      IsSplitRepresentationClass.mem_k0 (V := V) ⟨p, π, e, T, hπc, hπ, he, rfl, hT, hr, hVT⟩
    have h : Ψ ⟨_, hk⟩ = equivariantK0.of (EquivariantIdempotent.ofRep 1 V hV) :=
      equivariantK0.eq_of_character_eq fun g => by
        refine (hres _ g).trans ((character_k0Equiv_of_realisation hπ he hT
          (hr.trans (congrArg Set.range (matrixOperator_idempotent e p he)))
          (fun g v => funext fun i => (hVT g v i).trans (tensorAction_apply _ _ _ _ _).symm) hk
          (splittingHom hπ g) (z := 1) (one_smul ℂ _).symm).trans ?_)
        rw [one_mul, equivariantK0.character_of_ofRep]
        rfl
    rw [← h, AddEquiv.trans_apply, AddEquiv.symm_apply_apply, σ.coe_twistedKEquiv]
  refine ⟨Ψ.symm.trans σ.twistedKEquiv, fun V hV c => ⟨hclass V hV c, fun hc => ?_⟩⟩
  obtain ⟨c', hc'⟩ := exists_isClassFor hπc hπ hV
  rwa [hc, ← hclass V hV c' hc']

/-- **The twisted group of a point is the representation ring** of any compact group, if the
twisting is split, and the classes of a representation are the images there of its products with
the characters of the group. -/
theorem exists_addEquiv_of_splitting
    (hπc : ∀ v : H, Continuous fun g => (π g : H →L[ℂ] H) v) (hπ : ∀ g, g • p = σ.act p (π g)) :
    ∃ Φ : equivariantK0 (1 : G →* (ℂ →ₐ[ℂ] ℂ)) ≃+ σ.twistedK,
      ∀ {k : ℕ} (V : G →* Matrix (Fin k) (Fin k) ℂ), Continuous V → ∀ c : equivariantK0 σ.action,
        σ.IsSplitRepresentationClass V c ↔ ∃ (χ : G →* Circle) (W : G →* Matrix (Fin k) (Fin k) ℂ)
          (hW : Continuous W), Continuous χ ∧ (∀ g, W g = χ g • V g) ∧
            c = Φ (equivariantK0.of (EquivariantIdempotent.ofRep 1 W hW)) := by
  obtain ⟨Φ, hΦ⟩ := exists_addEquiv_isClassFor hπc hπ
  refine ⟨Φ, fun V hV c => (isSplitRepresentationClass_iff hπc hπ).trans ⟨?_, ?_⟩⟩
  · rintro ⟨χ, hχ, h⟩
    exact ⟨χ, smulRep χ V, continuous_smulRep hχ hV, hχ, fun _ => rfl, (hΦ _ _ c).1 h⟩
  · rintro ⟨χ, W, hW, hχ, hWV, h⟩
    obtain rfl : W = smulRep χ V := MonoidHom.ext hWV
    exact ⟨χ, hχ, (hΦ _ hW c).2 h⟩

/-- **The twisted group of a point is the representation ring** of a compact, simply connected
group, and the class of a representation is its image there. -/
theorem exists_addEquiv [SimplyConnectedSpace G] [LocallyPathConnectedSpace G]
    (σ : CompactOperatorBundle G Z H Q) :
    ∃ Φ : equivariantK0 (1 : G →* (ℂ →ₐ[ℂ] ℂ)) ≃+ σ.twistedK,
      ∀ {k : ℕ} (V : G →* Matrix (Fin k) (Fin k) ℂ) (hV : Continuous V)
        (c : equivariantK0 σ.action), σ.IsSplitRepresentationClass V c ↔
          c = Φ (equivariantK0.of (EquivariantIdempotent.ofRep 1 V hV)) := by
  obtain ⟨p, -⟩ := σ.surjective_proj default
  obtain ⟨π, hπc, hπ⟩ := σ.exists_splitting p fun _ => Subsingleton.elim _ _
  obtain ⟨Φ, hΦ⟩ := exists_addEquiv_isClassFor hπc hπ
  refine ⟨Φ, fun V hV c => ⟨fun hc => ?_, fun hc => ?_⟩⟩
  · obtain ⟨χ, hχ, h⟩ := (isSplitRepresentationClass_iff hπc hπ).1 hc
    rw [monoidHom_circle_eq_one hχ, show smulRep 1 V = V from
      MonoidHom.ext fun g => one_smul Circle (V g)] at h
    exact (hΦ V hV c).1 h
  · obtain ⟨e, T, h⟩ := (hΦ V hV c).2 hc
    exact ⟨p, π, e, T, hπc, hπ, h⟩

end FurtherNotions.RepresentationClass
