import Canon.Lemmas.InfinityCat.AdjunctionRestriction
import Canon.Lemmas.InfinityCat.CommutativeModules.ObjectsOverUnderlying
import Canon.Lemmas.InfinityCat.PrLLimits.InvertiblePart
import Canon.Lemmas.InfinityCat.Straightening.AssociatedUnique

/-!
# Full submodules

A full subcategory of the underlying infinity-category of a module over a symmetric monoidal
infinity-category that is closed under the action spans a full submodule.

See more: Lurie, *Higher algebra*, Section 4.2.3.

## Main results

* `InfinityCat.IsCommutativeModule.fullSubmodule`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits

noncomputable section

namespace InfinityCat

/-- An equivalence restricts to an equivalence between a part closed under invertible edges and
its preimage. -/
theorem IsEquivalence.exists_restrict_preimage {X Y : SSet.{u}} {F : X ⟶ Y} (h : IsEquivalence F)
    {Q : Set (Y _⦋0⦌)} (hQ : ∀ {a b : Y _⦋0⦌} (g : Edge a b), IsInvertibleEdge g → a ∈ Q → b ∈ Q) :
    ∃ F' : (fullSubcomplex X {x | F.app _ x ∈ Q} : SSet.{u}) ⟶ (fullSubcomplex Y Q : SSet.{u}),
      F' ≫ (fullSubcomplex Y Q).ι = (fullSubcomplex X {x | F.app _ x ∈ Q}).ι ≫ F ∧
        IsEquivalence F' := by
  obtain ⟨hX, hY, G, ⟨η, η₀, η₁, hη⟩, ⟨ε, ε₀, ε₁, hε⟩⟩ := h
  refine exists_isEquivalence_restrict_fullSubcomplex η ε η₀ η₁ ε₀ ε₁ (fun x hx => hx)
    (fun y hy => ?_) (fun x _ => hη x) fun y _ => hε y
  obtain ⟨I⟩ := (hε y).nonempty_invStruct
  have h₀ : Y.δ 1 (yonedaEquiv (lift (const y) (𝟙 Δ[1]) ≫ ε)) = F.app _ (G.app _ y) := by
    rw [δ_one_component, ε₀]; rfl
  have h₁ : Y.δ 0 (yonedaEquiv (lift (const y) (𝟙 Δ[1]) ≫ ε)) = y := by
    rw [δ_zero_component, ε₁]; rfl
  change F.app _ (G.app _ y) ∈ Q
  rw [← h₀]
  exact hQ I.inv ⟨_, _, ⟨I.invHomId⟩, ⟨I.homInvId⟩⟩ (h₁.symm ▸ hy)

/-- Between objects without acting points an edge lies over the degenerate edge: the set without
points has no other endomorphism. -/
theorem app_eq_σ_pt_zero {M : SSet.{u}} (s : M ⟶ NMarked.{u} Unit)
    {x y : (fibre s (NMarked.pt 0) : SSet.{u}) _⦋0⦌} (g : Edge x.1 y.1) :
    s.app _ g.edge = (NMarked.{u} Unit).σ 0 (NMarked.pt 0) := by
  obtain ⟨φ, hφ⟩ := nerve.edgeMk_surjective (C := MarkedFin.{u} Unit)
    (x := MarkedFin.of 0) (y := MarkedFin.of 0)
    (Edge.mk (s.app _ g.edge)
      ((g.map s).src_eq.trans ((vertex_mem_fibre_iff _ _ _).1 x.2))
      ((g.map s).tgt_eq.trans ((vertex_mem_fibre_iff _ _ _).1 y.2)))
  refine (congrArg Edge.edge hφ.symm).trans ?_
  rw [show φ = 𝟙 _ from funext fun i : Fin 0 => i.elim0, nerve.edgeMk_id]
  rfl

/-- An invertible edge between objects without acting points lies in their fibre, where it is
invertible. -/
theorem exists_isInvertibleEdge_fibre_pt_zero {M : SSet.{u}} {s : M ⟶ NMarked.{u} Unit}
    (hs : IsCoCartesianFibration s) {x y : (fibre s (NMarked.pt 0) : SSet.{u}) _⦋0⦌}
    (g : Edge x.1 y.1) (hg : IsInvertibleEdge g) : ∃ g' : Edge x y, IsInvertibleEdge g' := by
  have : Quasicategory (NMarked.{u} Unit) := inferInstanceAs (Quasicategory (nerve _))
  have := hs.1
  have : Quasicategory M := SSet.quasicategory_of_innerFibration s
  let g' : Edge x y := Edge.mk
    ⟨g.edge, (Subcomplex.mem_ofSimplex_obj_iff _ _).2
      ⟨SimplexCategory.σ 0, (app_eq_σ_pt_zero s g).symm⟩⟩
    (Subtype.ext g.src_eq) (Subtype.ext g.tgt_eq)
  exact ⟨g', isInvertibleEdge_of_edge_eq (f := Edge.mk' g'.edge) rfl
    (Straightening.isInvertibleEdge_fibre hs _
      (isCoCartesianEdge_of_isInvertibleEdge hs.1 g ((isInvertibleEdge_iff_edge g).1 hg)))⟩

namespace IsCommutativeModule

variable {V M : SSet.{u}} {q : V ⟶ NFin.{u}} {s : M ⟶ NMarked.{u} Unit} {r : M ⟶ V}
  {Q : Set (M _⦋0⦌)}
  (hiso : ∀ {x y : M _⦋0⦌} (g : Edge x y), s.app _ x = NMarked.pt 0 → IsInvertibleEdge g →
    x ∈ Q → y ∈ Q)
  (hact : ∀ e e' : M _⦋1⦌, s.app _ e = (nerve.edgeMk (MarkedFin.forgetPoints.{u} 1)).edge →
    s.app _ e' = (nerve.edgeMk MarkedFin.markOne.{u}).edge → IsCoCartesianEdge s e →
    IsCoCartesianEdge s e' → M.δ 1 e = M.δ 1 e' → M.δ 0 e ∈ Q → M.δ 0 e' ∈ Q)

/-- Invertible edges keep the objects of a full submodule. -/
theorem mem_objectsOverUnderlying_of_isInvertibleEdge (h : IsCommutativeModule q s r)
    (hP : IsPushforwardClosed s (objectsOverUnderlying s Q)) {x y : M _⦋0⦌} (g : Edge x y)
    (hg : IsInvertibleEdge g) (hx : x ∈ objectsOverUnderlying s Q) :
    y ∈ objectsOverUnderlying s Q := by
  have : Quasicategory (NMarked.{u} Unit) := inferInstanceAs (Quasicategory (nerve _))
  have := h.isCoCartesianFibration.1
  have : Quasicategory M := SSet.quasicategory_of_innerFibration s
  rw [← g.tgt_eq]
  exact hP g.edge (isCoCartesianEdge_of_isInvertibleEdge h.isCoCartesianFibration.1 g
    ((isInvertibleEdge_iff_edge g).1 hg)) (g.src_eq.symm ▸ hx)

include hiso in
/-- Over the set without points the objects of a full submodule are those of the part. -/
theorem mem_objectsOverUnderlying_zero_iff (h : IsCommutativeModule q s r) {x : M _⦋0⦌}
    (hx : s.app _ x = NMarked.pt 0) : x ∈ objectsOverUnderlying s Q ↔ x ∈ Q := by
  have he : s.app _ (M.σ 0 x) = (nerve.edgeMk (MarkedFin.forgetPoints.{u} 0)).edge := by
    rw [σ_naturality_apply, hx, show MarkedFin.forgetPoints.{u} 0 = 𝟙 (MarkedFin.of.{u} 0) from
      funext fun i => (i : Fin 0).elim0, nerve.edgeMk_id]
    rfl
  have := mem_objectsOverUnderlying_iff (Q := Q) h.isCoCartesianFibration hiso he
    (Straightening.isCoCartesianEdge_degenerateEdge h.isCoCartesianFibration x)
  rwa [show M.δ 1 (M.σ 0 x) = x from δ_comp_σ_succ_apply (0 : Fin 1) x,
    show M.δ 0 (M.σ 0 x) = x from δ_comp_σ_self'_apply (i := (0 : Fin 1)) rfl x] at this

include hiso hact in
/-- **A part closed under the action spans a full submodule.** -/
theorem fullSubmodule (h : IsCommutativeModule q s r) :
    IsCommutativeModule q ((fullSubcomplex M (objectsOverUnderlying s Q)).ι ≫ s)
      ((fullSubcomplex M (objectsOverUnderlying s Q)).ι ≫ r) := by
  have : Quasicategory (NMarked.{u} Unit) := inferInstanceAs (Quasicategory (nerve _))
  have := h.isCoCartesianFibration.1
  have : Quasicategory M := SSet.quasicategory_of_innerFibration s
  have hP := isPushforwardClosed_objectsOverUnderlying (Q := Q) h.isCoCartesianFibration hiso hact
  let P := objectsOverUnderlying s Q
  let ι := (fullSubcomplex M P).ι
  have hc : (ι ≫ r) ≫ q = (ι ≫ s) ≫ NMarked.collapse := by
    rw [Category.assoc, Category.assoc, h.comp_eq]
  refine ⟨h.isSymmetricMonoidal, hc, ?_, isCoCartesianFibration_fullSubfamily
    h.isCoCartesianFibration hP, fun e he => ?_, fun n => ?_⟩
  · refine (congrArg IsIsofibration ?_).mp (h.isIsofibration.comp_fullSubcomplex_ι
      (P := P) fun g hg hx => h.mem_objectsOverUnderlying_of_isInvertibleEdge hP g hg hx)
    exact pullback.hom_ext (by simp only [Category.assoc, pullback.lift_fst, P, ι])
      (by simp only [Category.assoc, pullback.lift_snd, P, ι])
  · rw [NatTrans.comp_app_apply]
    exact h.isCoCartesianEdge_map _
      (isCoCartesianEdge_of_fullSubfamily h.isCoCartesianFibration hP he)
  obtain ⟨F, ⟨H, ⟨hHp, hHc⟩, hH₀, hH₁⟩, hE⟩ := h.segal n
  have := hE.2.1
  let S : ∀ m, Set ((fibre s (NMarked.pt m) : SSet.{u}) _⦋0⦌) := fun m => {x | x.1 ∈ P}
  let j : ∀ m, (fibre (ι ≫ s) (NMarked.pt m) : SSet.{u}) ⟶ fibre s (NMarked.pt m) := fun m =>
    fibreMap (q := s) ι rfl (NMarked.pt m)
  have hiff : ∀ x, x.1 ∈ P ↔ (F.app (op ⦋0⦌) x).1 ∈ Q := fun x => by
    have he : s.app _ (yonedaEquiv (lift (SSet.const x) (𝟙 Δ[1]) ≫ H)) =
        (nerve.edgeMk (MarkedFin.forgetPoints.{u} n)).edge := by
      rw [← SSet.yonedaEquiv_comp, Category.assoc, hHp, lift_snd_assoc, Category.id_comp,
        Equiv.apply_symm_apply]
      rfl
    have e₀ : M.δ 1 (yonedaEquiv (lift (SSet.const x) (𝟙 Δ[1]) ≫ H)) = x.1 := by
      rw [δ_one_component, hH₀]; rfl
    have e₁ : M.δ 0 (yonedaEquiv (lift (SSet.const x) (𝟙 Δ[1]) ≫ H)) = (F.app _ x).1 := by
      rw [δ_zero_component, hH₁]; rfl
    rw [← e₀, ← e₁]
    exact mem_objectsOverUnderlying_iff h.isCoCartesianFibration hiso he (hHc x)
  have h₀ : ∀ z : (fibre s (NMarked.pt 0) : SSet.{u}) _⦋0⦌, z.1 ∈ P ↔ z.1 ∈ Q := fun z =>
    h.mem_objectsOverUnderlying_zero_iff hiso
      ((congrArg (fun φ => φ.app (op ⦋0⦌) z) (fibre_ι_comp s (NMarked.pt 0))).trans
        (SSet.const_app_vertex _ _))
  let K : (fibre (ι ≫ s) (NMarked.pt n) : SSet.{u}) ⊗ Δ[1] ⟶ M := j n ▷ Δ[1] ≫ H
  have hK₀ : ι₀ ≫ K = j n ≫ (fibre s (NMarked.pt n)).ι :=
    (ι₀_comp_assoc (j n) H).symm.trans (congrArg (j n ≫ ·) hH₀)
  have hK₁ : ι₁ ≫ K = j n ≫ F ≫ (fibre s (NMarked.pt 0)).ι :=
    (ι₁_comp_assoc (j n) H).symm.trans (congrArg (j n ≫ ·) hH₁)
  have hj : ∀ {m} (x : (fibre (ι ≫ s) (NMarked.pt m) : SSet.{u}) _⦋0⦌),
      ((j m).app _ x).1 ∈ P := fun x => (vertex_mem_fullSubcomplex_iff _).1 x.1.2
  have hFP : ∀ x, (F.app _ ((j n).app _ x)).1 ∈ P := fun x => (h₀ _).2 ((hiff _).1 (hj x))
  have hr : Subcomplex.range K ≤ fullSubcomplex M P := range_le_fullSubcomplex K fun y => by
    obtain ⟨x, t⟩ := y
    obtain ⟨b, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective t
    match b with
    | 0 => exact Set.mem_of_eq_of_mem (congrArg (fun φ => φ.app (op ⦋0⦌) x) hK₀) (hj x)
    | 1 => exact Set.mem_of_eq_of_mem (congrArg (fun φ => φ.app (op ⦋0⦌) x) hK₁) (hFP x)
  let G : (fibre (ι ≫ s) (NMarked.pt n) : SSet.{u}) ⟶ fibre (ι ≫ s) (NMarked.pt 0) :=
    Subcomplex.lift (Subcomplex.lift (j n ≫ F ≫ (fibre s (NMarked.pt 0)).ι)
        (range_le_fullSubcomplex _ hFP))
      (range_le_fibre _ _ _ (by
        refine (Category.assoc _ _ _).symm.trans ?_
        rw [Subcomplex.lift_ι, Category.assoc, Category.assoc, fibre_ι_comp, comp_const,
          comp_const]))
  have hG : G ≫ j 0 = j n ≫ F := by
    rw [← cancel_mono (fibre s (NMarked.pt 0)).ι]
    rfl
  refine ⟨G, ⟨Subcomplex.lift K hr, ⟨?_, fun x => ?_⟩, ?_, ?_⟩, ?_⟩
  · rw [← Category.assoc, Subcomplex.lift_ι, Category.assoc, hHp, whiskerRight_snd_assoc]
  · refine isCoCartesianEdge_fullSubcomplex_ι_comp s P _ ?_
    have hK : IsCoCartesianEdge s (yonedaEquiv (lift (SSet.const x) (𝟙 Δ[1]) ≫ K)) := by
      rw [lift_whiskerRight_assoc, SSet.const_comp]
      exact hHc _
    exact Set.mem_of_eq_of_mem (s := {e | IsCoCartesianEdge s e}) rfl hK
  · exact (cancel_mono (fullSubcomplex M P).ι).1 hK₀
  · exact (cancel_mono (fullSubcomplex M P).ι).1 hK₁
  let R := fibreMapOver NMarked.collapse r h.comp_eq (NMarked.pt n)
  let A := (fibre q (NMarked.collapse.app _ (NMarked.pt.{u} (ι := Unit) n)) : SSet.{u})
  let B := (fibre s (NMarked.pt.{u} (ι := Unit) 0) : SSet.{u})
  let T : Set ((A ⊗ B : SSet.{u}) _⦋0⦌) := {z | z.2.1 ∈ Q}
  have hT : ∀ {a b : (A ⊗ B : SSet.{u}) _⦋0⦌} (g : Edge a b), IsInvertibleEdge g →
      a ∈ T → b ∈ T := fun {a b} g hg ha =>
    hiso ((g.map (snd A B)).map (fibre s (NMarked.pt 0)).ι)
      ((congrArg (fun φ => φ.app (op ⦋0⦌) a.2) (fibre_ι_comp s (NMarked.pt 0))).trans
        (SSet.const_app_vertex _ _))
      ((hg.map _).map _) ha
  obtain ⟨E, hEι, hEe⟩ := hE.exists_restrict_preimage hT
  have hSn : {x : (fibre s (NMarked.pt n) : SSet.{u}) _⦋0⦌ | x.1 ∈ P} =
      {x | (lift R F).app _ x ∈ T} := Set.ext fun x => hiff x
  obtain ⟨θn, hθn, hθn'⟩ : ∃ θ : (fibre (ι ≫ s) (NMarked.pt n) : SSet.{u}) ⟶
      (fullSubcomplex _ {x | (lift R F).app _ x ∈ T} : SSet.{u}),
      IsIso θ ∧ θ ≫ (fullSubcomplex _ _).ι ≫ (fibre s (NMarked.pt n)).ι =
        (fibre (ι ≫ s) (NMarked.pt n)).ι ≫ ι :=
    hSn ▸ exists_isIso_fibre_fullSubfamily s P (NMarked.pt n)
  obtain ⟨θ₀, hθ₀, hθ₀'⟩ := exists_isIso_fibre_fullSubfamily s P (NMarked.pt 0)
  let U := fullSubcomplex B (S 0)
  let m : (fullSubcomplex (A ⊗ B) T : SSet.{u}) ⟶ A ⊗ (U : SSet.{u}) :=
    lift ((fullSubcomplex _ T).ι ≫ fst A B) (Subcomplex.lift ((fullSubcomplex _ T).ι ≫ snd A B)
      (range_le_fullSubcomplex _ fun z => (h₀ _).2 ((vertex_mem_fullSubcomplex_iff (P := T) _).1
        z.2)))
  let m' : (A ⊗ (U : SSet.{u}) : SSet.{u}) ⟶ (fullSubcomplex (A ⊗ B) T : SSet.{u}) :=
    Subcomplex.lift (A ◁ U.ι) (range_le_fullSubcomplex _ fun z => (h₀ _).1
      ((vertex_mem_fullSubcomplex_iff (P := S 0) _).1 z.2.2))
  let e : (fullSubcomplex (A ⊗ B) T : SSet.{u}) ≅ A ⊗ (U : SSet.{u}) := ⟨m, m', rfl, rfl⟩
  have := hθn
  have := hθ₀
  have := hEe.1
  have := h.isSymmetricMonoidal.isCoCartesianFibration.1
  have := quasicategory_fibre q (NMarked.collapse.app _ (NMarked.pt.{u} (ι := Unit) n))
  let θn₁ : (fibre (ι ≫ s) (NMarked.pt n) : SSet.{u}) ≅
      (fullSubcomplex _ {x | (lift R F).app _ x ∈ T} : SSet.{u}) := asIso θn
  refine (congrArg IsEquivalence ?_).mp
    (hEe.iso_comp_iso θn₁ (e ≪≫ whiskerLeftIso A (asIso θ₀).symm))
  have hθn₁ : θn₁.hom ≫ (fullSubcomplex _ {x | (lift R F).app _ x ∈ T}).ι = j n := by
    rw [← cancel_mono (fibre s (NMarked.pt n)).ι]
    exact (Category.assoc _ _ _).trans hθn'
  have h₁ : θn₁.hom ≫ E ≫ (fullSubcomplex (A ⊗ B) T).ι = j n ≫ lift R F :=
    (congrArg (θn₁.hom ≫ ·) hEι).trans ((Category.assoc _ _ _).symm.trans
      (congrArg (· ≫ lift R F) hθn₁))
  refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
  · have h₂ : θn₁.hom ≫ E ≫ (fullSubcomplex (A ⊗ B) T).ι ≫ fst A B = j n ≫ R :=
      ((Category.assoc _ _ _).trans (congrArg (θn₁.hom ≫ ·) (Category.assoc _ _ _))).symm.trans
        ((congrArg (· ≫ fst A B) h₁).trans ((Category.assoc _ _ _).trans
          (congrArg (j n ≫ ·) (lift_fst R F))))
    simp only [e, m, Iso.trans_hom, whiskerLeftIso_hom, Category.assoc,
      whiskerLeft_fst, lift_fst]
    refine h₂.trans ?_
    rw [← cancel_mono (fibre q _).ι]
    rfl
  · have h₂ : θn₁.hom ≫ E ≫ (fullSubcomplex (A ⊗ B) T).ι ≫ snd A B = j n ≫ F :=
      ((Category.assoc _ _ _).trans (congrArg (θn₁.hom ≫ ·) (Category.assoc _ _ _))).symm.trans
        ((congrArg (· ≫ snd A B) h₁).trans ((Category.assoc _ _ _).trans
          (congrArg (j n ≫ ·) (lift_snd R F))))
    rw [← cancel_mono θ₀, ← cancel_mono U.ι]
    simp only [e, m, Iso.trans_hom, whiskerLeftIso_hom, Category.assoc,
      whiskerLeft_snd_assoc, lift_snd_assoc, Iso.symm_hom, asIso_inv,
      IsIso.inv_hom_id_assoc, Subcomplex.lift_ι]
    have hj₀ : j 0 = θ₀ ≫ U.ι := (cancel_mono (fibre s (NMarked.pt 0)).ι).1
      (hθ₀'.symm.trans (Category.assoc _ _ _).symm)
    exact h₂.trans (hG.symm.trans ((congrArg (G ≫ ·) hj₀).trans
      ((congrArg (· ≫ θ₀ ≫ U.ι) (lift_snd (fibreMapOver NMarked.collapse (ι ≫ r) hc
        (NMarked.pt n)) G)).symm.trans (Category.assoc _ _ _))))

end IsCommutativeModule

end InfinityCat
