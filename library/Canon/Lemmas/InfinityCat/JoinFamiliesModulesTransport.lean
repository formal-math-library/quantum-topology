import Canon.InfinityCat.ModuleTransport
import Canon.Lemmas.FurtherTheory.InfinityCat.ModuleRestrictionCartesian
import Canon.Lemmas.InfinityCat.JoinFamiliesModulesFibre
import Canon.Lemmas.InfinityCat.JoinFamiliesMonoidal

/-!
# Transport and restriction of modules in a join-semilattice

For a partial order with finite joins, joining with the element of the target is transport along
an edge of algebras and the inclusion of the elements above it is restriction, and every
transport and restriction has these values.

## Main results

* `InfinityCat.ModFam.isModuleTransport_transportMap`, `InfinityCat.ModFam.moduleValue_transport`.
* `InfinityCat.ModFam.isModuleRestriction_restrictionMap`,
  `InfinityCat.ModFam.moduleValue_restriction`.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
open ChainFactorization.JoinFam

namespace InfinityCat

namespace ModFam

variable {L : Type u} [SemilatticeSup L] [OrderBot L]
  {A B : (operadAlgebras (𝟙 NFin.{u}) (JoinFam.proj L) : SSet.{u}) _⦋0⦌}

/-- Joining with the element of the target is transport. -/
theorem isModuleTransport_transportMap (f : Edge A B) :
    IsModuleTransport (JoinFam.proj L) f (transportMap f) := by
  refine ⟨transportHomotopy A (algebraValue B), ?_, ?_, ?_, ?_, fun k => ?_⟩
  · rw [transportHomotopy, Category.assoc, Category.assoc, toModules_toAlgebras]
    refine hom_ext_algebras fun t => ?_
    obtain ⟨k, i⟩ := t
    obtain ⟨i, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective i
    refine (algebraValue_toAlgebras _).trans ?_
    have hA : (pairVertex k.1).base = algebraValue A := base_pairVertex_over k
    fin_cases i
    · exact hA.trans (congrArg algebraValue
        ((yonedaEquiv_symm_app_zero f.edge).trans f.src_eq).symm)
    · refine (sup_eq_right.2 ?_).trans (congrArg algebraValue
        ((yonedaEquiv_symm_app_one f.edge).trans f.tgt_eq).symm)
      have hle := algebraValue_mono (yonedaEquiv.symm f.edge) (show (0 : Fin 2) ≤ 1 by decide)
      rw [yonedaEquiv_symm_app_zero, yonedaEquiv_symm_app_one, f.src_eq, f.tgt_eq] at hle
      exact le_of_eq_of_le hA hle
  · rw [transportHomotopy, Category.assoc, Category.assoc, toModules_toFinPointed]
    refine (congrArg (overPairs A ▷ Δ[1] ≫ ·) (nerveHomotopy_comp_nerveMap_eq_whiskerRight
      (toPushBase (algebraValue B)) (index L))).trans ?_
    have e : nerveHomotopy (Functor.whiskerRight (toPushBase (algebraValue B)) (index L)) =
        fst _ _ ≫ nerveMap (index L) :=
      (congrArg nerveHomotopy (whiskerRight_toPushBase (algebraValue B))).trans (nerveHomotopy_id _)
    refine (congrArg (overPairs A ▷ Δ[1] ≫ ·) e).trans ?_
    rw [whiskerRight_fst_assoc, commutativeModulesOver.proj, ← toModules_toFinPointed]
    exact congrArg (fst _ Δ[1] ≫ ·) (overPairs_toModules_assoc _)
  · rw [transportHomotopy, ← Category.assoc, ι₀_comp, Category.assoc, ι₀_nerveHomotopy_assoc]
    exact (congrArg (overPairs A ≫ ·) (Category.id_comp (toModules L))).trans overPairs_toModules
  · rw [transportHomotopy, ← Category.assoc, ι₁_comp, Category.assoc, ι₁_nerveHomotopy_assoc,
      transportMap, Subcomplex.lift_ι, Category.assoc]
  · let w : ModFam L := pairVertex k.1
    have hk : (overPairs A).app _ k = nerveEquiv.symm w := (nerveEquiv.symm_apply_apply _).symm
    have e : yonedaEquiv (lift (const k) (𝟙 Δ[1]) ≫ transportHomotopy A (algebraValue B)) =
        (toModules L).app (op ⦋1⦌)
          (ComposableArrows.mk₁ ((toPushBase (algebraValue B)).app w)) := by
      rw [transportHomotopy, lift_whiskerRight_assoc, const_comp, hk, ← Category.assoc,
        SSet.yonedaEquiv_comp, component_nerveHomotopy]
    rw [e]
    exact isCoCartesianEdge_proj _ fun b => le_trans (sup_le (le_sup_of_le_right
      (JoinFam.le_push _ _ rfl)) (le_sup_of_le_left le_sup_right)) le_rfl

/-- Every transport joins the element of a module with the element of the target. -/
theorem moduleValue_transport (f : Edge A B)
    {T : (commutativeModulesOver (JoinFam.proj L) A : SSet.{u}) ⟶
      commutativeModulesOver (JoinFam.proj L) B}
    (hT : IsModuleTransport (JoinFam.proj L) f T)
    (M : (underlying (commutativeModulesOver.proj (JoinFam.proj L) A) : SSet.{u}) _⦋0⦌) :
    vertexFam ((commutativeModules.forget (JoinFam.proj L)).app _ (T.app _ M.1).1) =
      ⟨1, fun _ => moduleValue M ⊔ algebraValue B⟩ := by
  obtain ⟨h, -, hFin, h₀, h₁, hco⟩ := hT
  let e := yonedaEquiv (lift (const M.1) (𝟙 Δ[1]) ≫ h)
  let t : (nerve (ModFam L)) _⦋1⦌ := (modulesIso L).inv.app _ e
  obtain ⟨P, Q, g, hg⟩ := ComposableArrows.mk₁_surjective (t : ComposableArrows (ModFam L) 1)
  have he : e = (toModules L).app (op ⦋1⦌) (ComposableArrows.mk₁ g) := by
    have hh : ((modulesIso L).inv ≫ (modulesIso L).hom).app (op ⦋1⦌) e = e := by
      rw [(modulesIso L).inv_hom_id]
      rfl
    exact hh.symm.trans (congrArg ((toModules L).app (op ⦋1⦌)) hg)
  have hP : P = pairVertex M.1.1 := by
    have h' : (commutativeModules (JoinFam.proj L)).δ 1 e = M.1.1 :=
      (δ_one_component h M.1).trans (congrArg (fun φ => φ.app _ M.1) h₀)
    rw [pairVertex, ← h']
    refine Eq.trans ?_ (congrArg (fun z : ComposableArrows (ModFam L) 0 => z.left)
      (δ_naturality_apply (modulesIso L).inv 1 e)).symm
    exact (congrArg (fun z : ComposableArrows (ModFam L) 1 => z.obj 0) hg).symm
  have hQ : Q = pairVertex (T.app _ M.1).1 := by
    have h' : (commutativeModules (JoinFam.proj L)).δ 0 e = (T.app _ M.1).1 :=
      (δ_zero_component h M.1).trans (congrArg (fun φ => φ.app _ M.1) h₁)
    rw [pairVertex, ← h']
    refine Eq.trans ?_ (congrArg (fun z : ComposableArrows (ModFam L) 0 => z.left)
      (δ_naturality_apply (modulesIso L).inv 0 e)).symm
    exact (congrArg (fun z : ComposableArrows (ModFam L) 1 => z.obj 1) hg).symm
  have hb : Q.base = algebraValue B := hQ ▸ base_pairVertex_over (T.app _ M.1)
  have hα : ComposableArrows.mk₁ ((index L).map g) =
      ComposableArrows.mk₁ (𝟙 (FinPtd.of.{u} 1)) := by
    refine (nerveMap_app_mk₁ (index L) g).symm.trans ?_
    refine (congrArg (fun φ => φ.app (op ⦋1⦌) (ComposableArrows.mk₁ g))
      toModules_toFinPointed).symm.trans ?_
    refine (congrArg ((commutativeModules.toFinPointed _).app _) he).symm.trans ?_
    refine (congrArg (fun φ => yonedaEquiv (lift (const M.1) (𝟙 Δ[1]) ≫ φ)) hFin).trans ?_
    rw [component_fst_comp, (vertex_mem_fibre_iff _ _ _).1 M.2]
    exact ComposableArrows.ext₁ rfl rfl (by simp; rfl)
  obtain ⟨hPc, hQc, hg₁⟩ := (mk₁_eq_mk₁_iff _ _).1 hα
  have hup := le_of_isCoCartesianEdge_proj g (he ▸ hco M.1)
  have hid : ∀ (a : Fin P.fam.card) (b : Fin Q.fam.card), g.1.1 a = some b := by
    obtain ⟨pb, ⟨pc, pm⟩, pl⟩ := P
    obtain ⟨qb, ⟨qc, qm⟩, ql⟩ := Q
    obtain rfl : pc = 1 := congrArg ULift.down hPc
    obtain rfl : qc = 1 := congrArg ULift.down hQc
    intro a b
    refine (congrFun hg₁ a).trans ?_
    simp only [Category.id_comp]
    exact congrArg some (Subsingleton.elim (α := Fin 1) _ _)
  rw [← toModules_pairVertex (T.app _ M.1).1, ← hQ]
  refine (congrArg vertexFam (congrArg (fun φ => φ.app (op ⦋0⦌) (nerveEquiv.symm Q))
    toModules_forget)).trans ?_
  have hQc' : Q.fam.card = 1 := congrArg ULift.down hQc
  have hPc' : P.fam.card = 1 := congrArg ULift.down hPc
  refine ext_memOr (P := Q.fam) hQc' rfl ⊥ fun j => ?_
  obtain rfl : j = 0 := Subsingleton.elim _ _
  let a : Fin P.fam.card := ⟨0, by omega⟩
  let b : Fin Q.fam.card := ⟨0, by omega⟩
  have eM : moduleValue M = P.fam.mem a := by
    rw [moduleValue, objectValue, ← hP]
    exact dif_pos _
  have eQ : memOr Q.fam ⊥ (0 : Fin 1) = Q.fam.mem b := dif_pos _
  rw [eQ, show memOr (⟨1, fun _ => moduleValue M ⊔ algebraValue B⟩ : JoinFam L) ⊥ (0 : Fin 1) =
    moduleValue M ⊔ algebraValue B from dif_pos Nat.one_pos, eM, ← hb]
  refine le_antisymm ((hup b).trans (sup_le le_sup_right (JoinFam.push_le _ _ fun a' _ =>
    le_sup_of_le_left (le_of_eq (congrArg P.fam.mem (Fin.ext (by omega)))))))
    (sup_le (g.1.2 a b (hid a b)) (Q.base_le b))

/-- The inclusion of the elements above the target is restriction. -/
theorem isModuleRestriction_restrictionMap (f : Edge A B) :
    IsModuleRestriction (JoinFam.proj L) f (restrictionMap f) := by
  have hle : algebraValue A ≤ algebraValue B := by
    have h := algebraValue_mono (yonedaEquiv.symm f.edge) (show (0 : Fin 2) ≤ 1 by decide)
    rwa [yonedaEquiv_symm_app_zero, yonedaEquiv_symm_app_one, f.src_eq, f.tgt_eq] at h
  refine KeepsUnderlying.isModuleRestriction ⟨moduleFamilies B ▷ Δ[1] ≫
    nerveHomotopy (withBaseHom (algebraValue B) (algebraValue A) hle) ≫ toModules L,
    ?_, ?_, ?_, ?_, fun k => ?_⟩
  · rw [Category.assoc, Category.assoc, toModules_toAlgebras]
    refine hom_ext_algebras fun t => ?_
    obtain ⟨k, i⟩ := t
    obtain ⟨i, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective i
    refine (algebraValue_toAlgebras _).trans ?_
    fin_cases i
    · exact congrArg algebraValue ((yonedaEquiv_symm_app_zero f.edge).trans f.src_eq).symm
    · exact congrArg algebraValue ((yonedaEquiv_symm_app_one f.edge).trans f.tgt_eq).symm
  · rw [Category.assoc, Category.assoc, toModules_toFinPointed]
    refine (congrArg (moduleFamilies B ▷ Δ[1] ≫ ·) ((nerveHomotopy_comp_nerveMap_eq_whiskerRight
      _ (index L)).trans ((congrArg nerveHomotopy (whiskerRight_withBaseHom_index _ _ hle)).trans
        (nerveHomotopy_id _)))).trans ?_
    rw [whiskerRight_fst_assoc]
    exact (congrArg (fst _ Δ[1] ≫ ·) modulePairs_index).trans (comp_const _ _)
  · rw [← Category.assoc, ι₀_comp, Category.assoc, ι₀_nerveHomotopy_assoc, restrictionMap,
      Subcomplex.lift_ι_assoc, Subcomplex.lift_ι, restrictionPairs, Category.assoc]
  · rw [← Category.assoc, ι₁_comp, Category.assoc, ι₁_nerveHomotopy_assoc, ← Category.assoc,
      moduleFamilies_withBase, modulePairs_toModules]
  · refine isInvertibleEdge_of_edge_eq
      (f := Edge.id ((moduleFamilies B ≫
        nerveMap (withBase (algebraValue B) (algebraValue B) le_rfl ⋙ family L)).app _ k)) ?_
      (isInvertibleEdge_id _)
    rw [Category.assoc, Category.assoc, toModules_forget]
    refine Eq.symm ?_
    refine (congrArg (fun φ => yonedaEquiv (lift (const k) (𝟙 Δ[1]) ≫ moduleFamilies B ▷ Δ[1] ≫ φ))
      ((nerveHomotopy_comp_nerveMap_eq_whiskerRight _ (family L)).trans
        ((congrArg nerveHomotopy (whiskerRight_withBaseHom _ _ hle)).trans
          (nerveHomotopy_id _)))).trans ?_
    rw [whiskerRight_fst_assoc]
    exact component_fst_comp _ k

/-- A restriction keeps the element of every module. -/
theorem moduleValue_restriction {f : Edge A B}
    {R : (underlying (commutativeModulesOver.proj (JoinFam.proj L) B) : SSet.{u}) ⟶
      underlying (commutativeModulesOver.proj (JoinFam.proj L) A)}
    (hR : IsModuleRestriction (JoinFam.proj L) f R)
    (M : (underlying (commutativeModulesOver.proj (JoinFam.proj L) B) : SSet.{u}) _⦋0⦌) :
    moduleValue (R.app _ M) = moduleValue M := by
  obtain ⟨h, -, hFin, h₀, h₁, hinv⟩ := (isModuleRestriction_iff_keepsUnderlying f R).1 hR
  let E := yonedaEquiv (lift (const M) (𝟙 Δ[1]) ≫ h ≫ commutativeModules.forget (JoinFam.proj L))
  have hsrc : (nerve (JoinFam L)).δ 1 E =
      ComposableArrows.mk₀ (⟨1, fun _ => moduleValue (R.app _ M)⟩ : JoinFam L) :=
    ((δ_one_component (h ≫ commutativeModules.forget _) M).trans
      (congrArg (fun φ => φ.app _ M) ((Category.assoc _ _ _).symm.trans
        (congrArg (· ≫ commutativeModules.forget (JoinFam.proj L)) h₀)))).trans
      (forget_module (R.app _ M))
  have htgt : (nerve (JoinFam L)).δ 0 E =
      ComposableArrows.mk₀ (⟨1, fun _ => moduleValue M⟩ : JoinFam L) :=
    ((δ_zero_component (h ≫ commutativeModules.forget _) M).trans
      (congrArg (fun φ => φ.app _ M) ((Category.assoc _ _ _).symm.trans
        (congrArg (· ≫ commutativeModules.forget (JoinFam.proj L)) h₁)))).trans
      (forget_module M)
  have hf : commutativeModules.forget (JoinFam.proj L) ≫ JoinFam.proj L =
      commutativeModules.toFinPointed (JoinFam.proj L) := by
    ext n x
    exact congrArg (fun φ => φ.app n (commutativeModules.diagonalPoint x))
      (CommutativeModuleSimplex.map_proj (q := JoinFam.proj L) x)
  have hEα : (E : ComposableArrows (JoinFam L) 1) ⋙ JoinFam.index L =
      NFin.{u}.σ 0 (NFin.pt 1) := by
    refine (component_comp (h ≫ commutativeModules.forget _) (JoinFam.proj L) M).symm.trans ?_
    rw [Category.assoc, hf, hFin, ← comp_const (fst _ Δ[1]), component_fst_comp, const_app_vertex]
  obtain ⟨g, l, ⟨θ⟩, -⟩ := hinv M
  have hθ₂ : (nerve (JoinFam L)).δ 2 θ.simplex = E := θ.d₂
  have hθ₁ : (nerve (JoinFam L)).δ 1 θ.simplex =
      (nerve (JoinFam L)).σ 0 ((nerve (JoinFam L)).δ 1 E) :=
    θ.d₁.trans (Edge.id_edge _)
  let t : ComposableArrows (JoinFam L) 2 := θ.simplex
  have o0 : t.obj 0 = ⟨1, fun _ => moduleValue (R.app _ M)⟩ :=
    congrArg (fun z : ComposableArrows (JoinFam L) 0 => z.left)
      ((congrArg ((nerve (JoinFam L)).δ 1) hθ₂).trans hsrc)
  have o1 : t.obj 1 = ⟨1, fun _ => moduleValue M⟩ :=
    congrArg (fun z : ComposableArrows (JoinFam L) 0 => z.left)
      ((congrArg ((nerve (JoinFam L)).δ 0) hθ₂).trans htgt)
  have o2 : t.obj 2 = ⟨1, fun _ => moduleValue (R.app _ M)⟩ :=
    (congrArg (fun z : ComposableArrows (JoinFam L) 1 => z.obj 1) hθ₁).trans
      (congrArg (fun z : ComposableArrows (JoinFam L) 0 => z.left) hsrc)
  let z : ComposableArrows FinPtd.{u} 2 := t ⋙ JoinFam.index L
  have hsub : ∀ {k : ℕ}, k = 1 → ∀ a a' : Fin k, a = a' := by
    rintro k rfl a a'
    exact Subsingleton.elim a a'
  have h01 : ∀ c c', z.map (homOfLE (show (0 : Fin 3) ≤ 1 by decide)) c = some c' := by
    obtain ⟨e, he⟩ := map_eq_some_of_eq_σ _ _
      ((congrArg (fun w : (nerve (JoinFam L)) _⦋1⦌ =>
        (w : ComposableArrows (JoinFam L) 1) ⋙ JoinFam.index L) hθ₂).trans hEα)
      (homOfLE (show (0 : Fin 2) ≤ 1 by decide))
    exact fun c c' => (he c).trans (congrArg some (hsub (congrArg JoinFam.card o1) _ _))
  have h02 : ∀ c c', z.map (homOfLE (show (0 : Fin 3) ≤ 2 by decide)) c = some c' := by
    obtain ⟨e, he⟩ := map_eq_some_of_eq_σ _ _
      ((congrArg (fun w : (nerve (JoinFam L)) _⦋1⦌ =>
        (w : ComposableArrows (JoinFam L) 1) ⋙ JoinFam.index L) hθ₁).trans
        (σ_naturality_apply (JoinFam.proj L) 0 ((nerve (JoinFam L)).δ 1 E)))
      (homOfLE (show (0 : Fin 2) ≤ 1 by decide))
    exact fun c c' => (he c).trans (congrArg some (hsub (congrArg JoinFam.card o2) _ _))
  let i0 : Fin (z.obj 0).card := ⟨0, lt_of_lt_of_eq Nat.one_pos (congrArg JoinFam.card o0).symm⟩
  let i1 : Fin (z.obj 1).card := ⟨0, lt_of_lt_of_eq Nat.one_pos (congrArg JoinFam.card o1).symm⟩
  let i2 : Fin (z.obj 2).card := ⟨0, lt_of_lt_of_eq Nat.one_pos (congrArg JoinFam.card o2).symm⟩
  have h12 : z.map (homOfLE (show (1 : Fin 3) ≤ 2 by decide)) i1 = some i2 := by
    have hcomp := congrFun (z.map_comp (homOfLE (show (0 : Fin 3) ≤ 1 by decide))
      (homOfLE (show (1 : Fin 3) ≤ 2 by decide))) i0
    refine ((congrArg (fun o => Option.bind o _) (h01 i0 i1)).symm.trans hcomp.symm).trans ?_
    exact h02 i0 i2
  have val : ∀ (y : L), memOr (⟨1, fun _ => y⟩ : JoinFam L) ⊥ 0 = y := fun _ => dif_pos Nat.one_pos
  refine le_antisymm ?_ ?_
  · have := memOr_le_of_index t z rfl ⊥ _ i0 i1 (h01 i0 i1)
    rw [o0, o1] at this
    exact le_of_eq_of_le (val _).symm (le_of_le_of_eq this (val _))
  · have := memOr_le_of_index t z rfl ⊥ _ i1 i2 h12
    rw [o1, o2] at this
    exact le_of_eq_of_le (val _).symm (le_of_le_of_eq this (val _))

end ModFam

end InfinityCat
