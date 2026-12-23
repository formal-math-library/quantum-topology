import Canon.InfinityCat.ModuleTransport
import Canon.Lemmas.InfinityCat.CoCartesianTransfer
import Canon.Lemmas.InfinityCat.CommutativeModules.Proofs.InvertibleEdges
import Canon.Lemmas.InfinityCat.EquivalenceCalculus
import Canon.Lemmas.InfinityCat.EquivalenceOverFibres
import Canon.Lemmas.InfinityCat.InverseOverBase

/-!
# Transport of modules along an invertible edge of algebras

Along an invertible edge of commutative algebras transports of modules exist, their components
are invertible, and the transport along the inverse edge is inverse to them over pointed finite
sets; so they are equivalences and symmetric monoidal functors.  No colimits are needed.

## Main results

* `InfinityCat.commutativeModules.exists_isModuleTransport_of_invertible`
* `InfinityCat.IsModuleTransport.areNaturallyEquivalentOver_id`
* `InfinityCat.IsModuleTransport.isEquivalence_of_invertible`
* `InfinityCat.IsModuleTransport.isSymMonFunctor_of_invertible`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

namespace InfinityCat

/-- An equivalence over the nerve of a category keeps coCartesian edges. -/
theorem IsEquivalence.isCoCartesianEdge_app_of_comp_eq {D : Type u} [Category.{0} D]
    {X X' : SSet.{u}} {T : X' ⟶ X} (hT : IsEquivalence T) {p : X ⟶ nerve D} {p' : X' ⟶ nerve D}
    (h : T ≫ p = p') {e : X' _⦋1⦌} (he : IsCoCartesianEdge p' e) :
    IsCoCartesianEdge p (T.app _ e) := by
  subst h
  exact hT.isCoCartesianEdge_app (fun _ ↦ Iso.refl _)
    (fun _ ↦ (Category.comp_id _).trans (Category.id_comp _).symm) he

/-- The map from modules to their algebras is an inner fibration. -/
theorem commutativeModules.innerFibration_toAlgebras {C : SSet.{u}} (q : C ⟶ NFin.{u})
    [InnerFibration q] : InnerFibration (toAlgebras q) := by
  have := innerFibration_proj q
  have : Quasicategory NFin.{u} := inferInstanceAs (Quasicategory (nerve _))
  have := innerFibration_fst (S := (operadAlgebras (𝟙 NFin.{u}) q : SSet.{u})) (K := NFin.{u})
  exact (innerFibration_iff _).2 ((lift_fst (toAlgebras q) (toFinPointed q)) ▸
    MorphismProperty.comp_mem _ (proj q) (fst _ _) (InnerFibration.mem) (InnerFibration.mem))

open commutativeModules

variable {C : SSet.{u}} {q : C ⟶ NFin.{u}} [IsSymmetricMonoidal q]
  {A B : (operadAlgebras (𝟙 NFin.{u}) q : SSet.{u}) _⦋0⦌}

/-- **Transports exist along invertible edges.** -/
theorem commutativeModules.exists_isModuleTransport_of_invertible (f : Edge A B)
    (hf : (operadAlgebras (𝟙 NFin.{u}) q : SSet.{u}).IsInvertibleEdge f.edge) :
    ∃ T, IsModuleTransport q f T := by
  have : InnerFibration q := IsSymmetricMonoidal.isCoCartesianFibration.1
  have := innerFibration_proj q
  have : Quasicategory (commutativeModules q) := quasicategory_commutativeModules q
  have : Quasicategory (operadAlgebras (𝟙 NFin.{u}) q : SSet.{u}) :=
    quasicategory_inf_fullSubcomplex _ _
  have : Quasicategory NFin.{u} := inferInstanceAs (Quasicategory (nerve _))
  have : Quasicategory ((operadAlgebras (𝟙 NFin.{u}) q : SSet.{u}) ⊗ NFin.{u}) :=
    have := innerFibration_fst (S := (operadAlgebras (𝟙 NFin.{u}) q : SSet.{u})) (K := NFin.{u})
    quasicategory_of_innerFibration (fst _ NFin.{u})
  obtain ⟨φ, hφa, hφp, hφ₀, hφv⟩ := exists_transformation_of_invertible f hf
  refine ⟨Subcomplex.lift (ι₁ ≫ φ) (range_le_fibre _ _ _ (by
    rw [Category.assoc, hφa, ι₁_snd_yonedaEquiv_symm, f.tgt_eq])), φ, hφa, hφp, hφ₀,
    (Subcomplex.lift_ι _ _).symm, fun x ↦ ?_⟩
  let e := SSet.yonedaEquiv (lift (SSet.const x) (𝟙 Δ[1]) ≫ φ)
  have he : (commutativeModules q).IsInvertibleEdge e := by
    obtain ⟨n, hn⟩ : ∃ n, NFin.pt.{u} n = (commutativeModulesOver.proj q A).app _ x :=
      ⟨_, nerveEquiv.injective ((nerveEquiv.apply_symm_apply _).trans rfl)⟩
    refine isInvertibleEdge_of_invertible_values (n := n) e ?_ ?_ (hφv.component x)
    · change (operadAlgebras (𝟙 NFin.{u}) q : SSet.{u}).IsInvertibleEdge
        ((toAlgebras q).app _ (SSet.yonedaEquiv _))
      rw [← SSet.yonedaEquiv_comp, Category.assoc, hφa, lift_snd_assoc, Category.id_comp,
        Equiv.apply_symm_apply]
      exact hf
    · change (toFinPointed q).app _ (SSet.yonedaEquiv _) = _
      rw [← SSet.yonedaEquiv_comp, Category.assoc, hφp, component_fst_comp, hn]
  exact isCoCartesianEdge_of_isInvertibleEdge (inferInstanceAs (InnerFibration (proj q)))
    (Edge.mk' e) he

namespace IsModuleTransport

/-- The components of a transport along an invertible edge are invertible. -/
theorem exists_invertible {f : Edge A B}
    {T : (commutativeModulesOver q A : SSet.{u}) ⟶ commutativeModulesOver q B}
    (hT : IsModuleTransport q f T)
    (hf : (operadAlgebras (𝟙 NFin.{u}) q : SSet.{u}).IsInvertibleEdge f.edge) :
    ∃ h : (commutativeModulesOver q A : SSet.{u}) ⊗ Δ[1] ⟶ commutativeModules q,
      h ≫ toAlgebras q = snd _ _ ≫ SSet.yonedaEquiv.symm f.edge ∧
        h ≫ toFinPointed q = fst _ _ ≫ commutativeModulesOver.proj q A ∧
        ι₀ ≫ h = (commutativeModulesOver q A).ι ∧
        ι₁ ≫ h = T ≫ (commutativeModulesOver q B).ι ∧ IsInvertibleTransformation h := by
  have : InnerFibration q := IsSymmetricMonoidal.isCoCartesianFibration.1
  have := innerFibration_proj q
  have : Quasicategory (operadAlgebras (𝟙 NFin.{u}) q : SSet.{u}) :=
    quasicategory_inf_fullSubcomplex _ _
  have : Quasicategory NFin.{u} := inferInstanceAs (Quasicategory (nerve _))
  have : Quasicategory ((operadAlgebras (𝟙 NFin.{u}) q : SSet.{u}) ⊗ NFin.{u}) :=
    have := innerFibration_fst (S := (operadAlgebras (𝟙 NFin.{u}) q : SSet.{u})) (K := NFin.{u})
    quasicategory_of_innerFibration (fst _ NFin.{u})
  have : Quasicategory (commutativeModules q) := quasicategory_commutativeModules q
  obtain ⟨h, ha, hp, h₀, h₁, hc⟩ := hT
  refine ⟨h, ha, hp, h₀, h₁, fun x ↦ (isInvertibleEdge_iff_edge _).2
    ((hc x).isInvertibleEdge_of_base inferInstance (Edge.mk' _) ?_)⟩
  have e : (lift (SSet.const x) (𝟙 Δ[1]) ≫ h) ≫ proj q = SSet.yonedaEquiv.symm f.edge ≫
      lift (𝟙 _) (SSet.const ((commutativeModulesOver.proj q A).app _ x)) := by
    rw [proj, comp_lift, comp_lift, Category.assoc, ha, Category.assoc, hp, lift_snd_assoc,
      Category.id_comp, Category.comp_id, lift_fst_assoc, const_comp, comp_const]
  rw [Edge.mk'_edge, ← SSet.yonedaEquiv_comp, e, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
  exact LocalizationExistence.isInvertibleEdge_app _ hf

omit [IsSymmetricMonoidal q] in
/-- A transport is over pointed finite sets. -/
theorem comp_proj {f : Edge A B}
    {T : (commutativeModulesOver q A : SSet.{u}) ⟶ commutativeModulesOver q B}
    (hT : IsModuleTransport q f T) :
    T ≫ commutativeModulesOver.proj q B = commutativeModulesOver.proj q A := by
  obtain ⟨h, -, hp, -, h₁, -⟩ := hT
  rw [commutativeModulesOver.proj, ← Category.assoc, ← h₁, Category.assoc, hp, ι₁_fst_assoc]

/-- **Transport and transport back is the identity over pointed finite sets.** -/
theorem areNaturallyEquivalentOver_id {f : Edge A B} {g : Edge B A}
    (σ : Edge.CompStruct f g (Edge.id A))
    (hf : (operadAlgebras (𝟙 NFin.{u}) q : SSet.{u}).IsInvertibleEdge f.edge)
    (hg : (operadAlgebras (𝟙 NFin.{u}) q : SSet.{u}).IsInvertibleEdge g.edge)
    {T : (commutativeModulesOver q A : SSet.{u}) ⟶ commutativeModulesOver q B}
    {U : (commutativeModulesOver q B : SSet.{u}) ⟶ commutativeModulesOver q A}
    (hT : IsModuleTransport q f T) (hU : IsModuleTransport q g U) :
    AreNaturallyEquivalentOver (commutativeModulesOver.proj q A) (𝟙 _) (T ≫ U) := by
  have : InnerFibration q := IsSymmetricMonoidal.isCoCartesianFibration.1
  have := innerFibration_proj q
  have := innerFibration_overProj A
  have : Quasicategory (operadAlgebras (𝟙 NFin.{u}) q : SSet.{u}) :=
    quasicategory_inf_fullSubcomplex _ _
  have : Quasicategory (commutativeModules q) := quasicategory_commutativeModules q
  have hUT := comp_proj hT
  obtain ⟨a, haa, hap, ha₀, ha₁, hai⟩ := exists_invertible hT hf
  obtain ⟨b, hba, hbp, hb₀, hb₁, hbi⟩ := exists_invertible hU hg
  let M : SSet.{u} := commutativeModulesOver q A
  let π : M ⊗ Δ[2] ⟶ (operadAlgebras (𝟙 NFin.{u}) q : SSet.{u}) ⊗ NFin.{u} :=
    lift (snd _ _ ≫ SSet.yonedaEquiv.symm σ.simplex)
      (fst _ _ ≫ commutativeModulesOver.proj q A)
  have hπ : ∀ (i : Fin 3), M ◁ SSet.stdSimplex.δ i ≫ π =
      lift (snd _ _ ≫ SSet.yonedaEquiv.symm ((operadAlgebras (𝟙 NFin.{u}) q : SSet.{u}).δ i
        σ.simplex)) (fst _ _ ≫ commutativeModulesOver.proj q A) := fun i ↦ by
    rw [comp_lift, whiskerLeft_snd_assoc, whiskerLeft_fst_assoc, InfinityCat.yonedaEquiv_symm_δ]
  obtain ⟨c, hc₀, hc₁, hcr, hci⟩ := exists_transformation_over_of_prism (r := proj q)
    (t := lift (SSet.const A) (commutativeModulesOver.proj q A)) a (T ▷ Δ[1] ≫ b)
    (by rw [ι₀_comp_assoc, hb₀, ha₁]) π
    (by rw [hπ, σ.d₂, proj, comp_lift, haa, hap])
    (by
      rw [hπ, σ.d₀, proj, comp_lift, Category.assoc, hba, whiskerRight_snd_assoc, Category.assoc,
        hbp, whiskerRight_fst_assoc, hUT])
    (by
      rw [hπ, σ.d₁, comp_lift, comp_const]
      refine congrArg (fun w ↦ lift w _) ?_
      rw [Edge.id_edge, ← stdSimplex.σ_comp_yonedaEquiv_symm, yonedaEquiv_symm_zero, comp_const,
        comp_const])
    hai (hbi.restrict T)
  have hca : c ≫ toAlgebras q = SSet.const A := by
    have := congrArg (· ≫ fst _ _) hcr
    rw [proj, Category.assoc, lift_fst, Category.assoc, lift_fst, comp_const] at this
    exact this
  let c' : M ⊗ Δ[1] ⟶ M := Subcomplex.lift c (range_le_fibre _ _ _ hca)
  have hc' : c' ≫ (commutativeModulesOver q A).ι = c := Subcomplex.lift_ι _ _
  refine areNaturallyEquivalentOver_of_transformation c' ?_ ?_ ?_ fun k ↦ ?_
  · rw [← cancel_mono (commutativeModulesOver q A).ι, Category.assoc, hc', hc₀, ha₀,
      Category.id_comp]
  · rw [← cancel_mono (commutativeModulesOver q A).ι, Category.assoc, hc', hc₁, ι₁_comp_assoc,
      hb₁, Category.assoc]
  · have := congrArg (· ≫ snd _ _) hcr
    rw [proj, Category.assoc, lift_snd, Category.assoc, lift_snd] at this
    rw [commutativeModulesOver.proj, ← Category.assoc, hc', this, Category.id_comp]
    rfl
  · have hA : (toAlgebras q).app _ (SSet.yonedaEquiv (lift (SSet.const k) (𝟙 Δ[1]) ≫ c)) =
        (operadAlgebras (𝟙 NFin.{u}) q : SSet.{u}).σ 0 A := by
      rw [← SSet.yonedaEquiv_comp, Category.assoc, hca, comp_const]
      exact const_app_one (A := (Δ[1] : SSet.{u})) A (SSet.yonedaEquiv (𝟙 _))
    have : InnerFibration (toAlgebras q) := innerFibration_toAlgebras q
    obtain ⟨e, he, hei⟩ := exists_invertible_fibre_edge
      (f := Edge.mk' (SSet.yonedaEquiv (lift (SSet.const k) (𝟙 Δ[1]) ≫ c))) (hci k) hA
    refine isInvertibleEdge_of_edge_eq (f := Edge.mk' e) (Subtype.ext (he.trans ?_)) hei
    rw [← hc', ← Category.assoc, SSet.yonedaEquiv_comp]
    rfl

/-- **Transport along an invertible edge is an equivalence.** -/
theorem isEquivalence_of_invertible {f : Edge A B}
    {T : (commutativeModulesOver q A : SSet.{u}) ⟶ commutativeModulesOver q B}
    (hT : IsModuleTransport q f T)
    (hf : (operadAlgebras (𝟙 NFin.{u}) q : SSet.{u}).IsInvertibleEdge f.edge) :
    IsEquivalence T := by
  have : InnerFibration q := IsSymmetricMonoidal.isCoCartesianFibration.1
  have : Quasicategory NFin.{u} := inferInstanceAs (Quasicategory (nerve _))
  have := innerFibration_overProj (q := q) A
  have := innerFibration_overProj (q := q) B
  have : Quasicategory (commutativeModulesOver q A : SSet.{u}) :=
    quasicategory_of_innerFibration (commutativeModulesOver.proj q A)
  have : Quasicategory (commutativeModulesOver q B : SSet.{u}) :=
    quasicategory_of_innerFibration (commutativeModulesOver.proj q B)
  have : Quasicategory (operadAlgebras (𝟙 NFin.{u}) q : SSet.{u}) :=
    quasicategory_inf_fullSubcomplex _ _
  obtain ⟨J⟩ := SSet.nonempty_invStruct_of_isIso_homMk f
    ((SSet.isInvertibleEdge_iff_isIso_homMk f).1 hf)
  have hg : (operadAlgebras (𝟙 NFin.{u}) q : SSet.{u}).IsInvertibleEdge J.inv.edge :=
    ⟨(show J.inv.InvStruct from ⟨_, J.invHomId, J.homInvId⟩).ofEq rfl⟩
  obtain ⟨U, hU⟩ := exists_isModuleTransport_of_invertible J.inv hg
  exact ⟨inferInstance, inferInstance, U,
    (areNaturallyEquivalentOver_id J.homInvId hf hg hT hU).areNaturallyEquivalent,
    (areNaturallyEquivalentOver_id J.invHomId hg hf hU hT).areNaturallyEquivalent.symm⟩

/-- **Transport along an invertible edge is symmetric monoidal.** -/
theorem isSymMonFunctor_of_invertible {f : Edge A B}
    {T : (commutativeModulesOver q A : SSet.{u}) ⟶ commutativeModulesOver q B}
    (hT : IsModuleTransport q f T)
    (hf : (operadAlgebras (𝟙 NFin.{u}) q : SSet.{u}).IsInvertibleEdge f.edge) :
    IsSymMonFunctor (commutativeModulesOver.proj q A) (commutativeModulesOver.proj q B) T := by
  exact ⟨comp_proj hT, fun _ he ↦
    (isEquivalence_of_invertible hT hf).isCoCartesianEdge_app_of_comp_eq (D := FinPtd.{u})
      (comp_proj hT) he⟩

end IsModuleTransport

end InfinityCat
