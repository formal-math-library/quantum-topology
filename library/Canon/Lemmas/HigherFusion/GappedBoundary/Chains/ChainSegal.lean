/-
The Segal conditions on the spaces of chains of endomorphisms of a complete fold Segal space.
-/
import Canon.HigherFusion.GappedBoundary.LoopCategory
import Canon.Lemmas.HigherCat.SegalAssoc
import Canon.Lemmas.HigherCat.HoPullbackComplete
import Canon.Lemmas.HigherCat.SegalSpaceInvariance
import Canon.Lemmas.HigherCat.UnderlyingSegalTerminal
import Canon.Lemmas.HigherCat.Contractible
import Canon.Lemmas.HigherCat.FirstDirection
import Canon.Lemmas.HigherFusion.GappedBoundary.Chains.PairEquivalence

/-!
# The Segal conditions on chains of endomorphisms

In a complete fold Segal space the chains of `a + 1` endomorphisms of an object are, up to
levelwise weak equivalence, pairs of an endomorphism and a chain of `a` endomorphisms. Hence
the homotopy category of chains of any length is that of tuples of endomorphisms.

* `HigherFusion.isCompleteNFoldSegal_endChainSpace`: the chains form complete fold Segal spaces.
* `HigherFusion.isWeakEquivalence_lift_firstEdge`: the decomposition.
-/

universe u

open CategoryTheory Limits Simplicial Opposite MonoidalCategory CartesianMonoidalCategory
  HigherCat HigherCat.NUpleSimplicialSpace

noncomputable section

namespace HigherFusion

section Powers

variable {m : ℕ} (P : NUpleSimplicialSpace.{u} m)

/-- A power with one more factor, the first factor split off. -/
def powerSplit (a : ℕ) : (∏ᶜ fun _ : Fin (a + 1) => P) ≅ P ⊗ ∏ᶜ fun _ : Fin a => P where
  hom := lift (Pi.π _ 0) (Pi.lift fun i => Pi.π (fun _ : Fin (a + 1) => P) i.succ)
  inv := Pi.lift (Fin.cases (fst _ _) fun i => snd _ _ ≫ Pi.π (fun _ : Fin a => P) i)
  hom_inv_id := by
    refine Pi.hom_ext _ _ fun i => ?_
    induction i using Fin.cases <;> simp
  inv_hom_id := by
    ext : 1
    · simp
    · refine Pi.hom_ext _ _ fun i => ?_
      simp

/-- The empty power is the point. -/
def powerZero : (Functor.const (Fin m → SimplexCategory)ᵒᵖ).obj (Δ[0] : SSet.{u}) ≅
    ∏ᶜ fun _ : Fin 0 => P where
  hom := Pi.lift fun i => i.elim0
  inv := toPoint _
  hom_inv_id := by
    ext k : 2
    exact SSet.stdSimplex.isTerminalObj₀.hom_ext _ _
  inv_hom_id := Pi.hom_ext _ _ fun i => i.elim0

/-- The constant space on the point is a fold Segal space. -/
theorem isNFoldSegal_const_point :
    IsNFoldSegal ((Functor.const (Fin m → SimplexCategory)ᵒᵖ).obj (Δ[0] : SSet.{u})) :=
  isNFoldSegal_of_forall_isTerminal _ fun _ => ⟨SSet.stdSimplex.isTerminalObj₀⟩

/-- Powers of fold Segal spaces are fold Segal spaces. -/
theorem isNFoldSegal_power (hP : IsNFoldSegal P) :
    ∀ a : ℕ, IsNFoldSegal (∏ᶜ fun _ : Fin a => P)
  | 0 => isNFoldSegal_const_point.of_iso (powerZero P)
  | a + 1 => (isNFoldSegal_tensor hP (isNFoldSegal_power hP a)).of_iso (powerSplit P a).symm

/-- Powers are complete in a direction in which their factors are. -/
theorem satisfiesCSS_power {i : Fin m} (hP : SatisfiesCSS P i) :
    ∀ a : ℕ, SatisfiesCSS (∏ᶜ fun _ : Fin a => P) i
  | 0 => (satisfiesCSS_const_point i).of_iso (powerZero P)
  | a + 1 => (hP.tensor (satisfiesCSS_power hP a)).of_iso (powerSplit P a).symm

end Powers

variable {n : ℕ} {Y : NUpleSimplicialSpace.{u} (n + 2)}

/-- The chains of endomorphisms form fold Segal spaces. -/
theorem isNFoldSegal_endChainSpace (hY : IsNFoldSegal Y) (y : Y.Obj) (a : SimplexCategory) :
    IsNFoldSegal (endChainSpace Y y a) :=
  isNFoldSegal_hoPullbackFunctor _ _ (hY.curry_obj a)
    (isNFoldSegal_power _ (hY.curry_obj ⦋0⦌) _) isNFoldSegal_const_point

/-- The spaces of chains are complete in a direction in which the space is. -/
theorem satisfiesCSS_endChainSpace {i : Fin (n + 1)} (h : SatisfiesCSS Y i.succ) (y : Y.Obj)
    (a : SimplexCategory) : SatisfiesCSS (endChainSpace Y y a) i :=
  .hoPullbackFunctor _ _ (h.curry_obj a) (satisfiesCSS_power _ (h.curry_obj ⦋0⦌) _)
    (satisfiesCSS_const_point i)

/-- The base of the chains of length `a + 1`, split as the first two vertices and the others. -/
def baseSplit (Y : NUpleSimplicialSpace.{u} (n + 2)) (a : ℕ) :
    (∏ᶜ fun _ : Fin (a + 2) => Y.curry.obj (op ⦋0⦌)) ≅
      Y.curry.obj (op ⦋0⦌) ⊗
        (Y.curry.obj (op ⦋0⦌) ⊗ ∏ᶜ fun _ : Fin a => Y.curry.obj (op ⦋0⦌)) :=
  powerSplit _ (a + 1) ≪≫ whiskerLeftIso _ (powerSplit _ a)

/-- The Segal condition in the form that splits off the first arrow. -/
theorem isWeakEquivalence_lift_first (S : SimplicialObject SSet.{u}) (hS : IsSegalSpace S)
    (a : ℕ) {f : S _⦋1⦌ ⟶ S _⦋0⦌} {g : S _⦋a⦌ ⟶ S _⦋0⦌}
    (hf : S.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op = f)
    (hg : S.map (SimplexCategory.const ⦋0⦌ ⦋a⦌ 0).op = g)
    (w : S.map (SimplexCategory.mkOfSucc (0 : Fin (a + 1))).op ≫ f = S.δ (0 : Fin (a + 2)) ≫ g) :
    IsWeakEquivalence (hoPullback.lift w) := by
  subst hf hg
  have key : ∀ (N : ℕ) (_ : N = 1 + a) (φ : (⦋1⦌ : SimplexCategory) ⟶ ⦋N⦌) (ψ : ⦋a⦌ ⟶ ⦋N⦌)
      (_ : ∀ i, ((φ.toOrderHom i : Fin (N + 1)) : ℕ) = (i : ℕ))
      (_ : ∀ i, ((ψ.toOrderHom i : Fin (N + 1)) : ℕ) = 1 + (i : ℕ))
      (w : S.map φ.op ≫ S.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op =
        S.map ψ.op ≫ S.map (SimplexCategory.const ⦋0⦌ ⦋a⦌ 0).op),
      IsWeakEquivalence (hoPullback.lift w) := by
    rintro N rfl φ ψ hφ hψ w
    obtain rfl : φ = SimplexCategory.subinterval (n := 1 + a) 0 1 (by omega) :=
      SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun i => Fin.ext (by
        rw [hφ]; simp [SimplexCategory.subinterval])))
    obtain rfl : ψ = SimplexCategory.subinterval (n := 1 + a) 1 a le_rfl :=
      SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun i => Fin.ext (by
        rw [hψ]; exact add_comm _ _)))
    have := hS.1 1
    have := hS.1 a
    have := hS.1 (1 + a)
    have := hS.1 0
    exact (hS.2 1 a).isWeakEquivalence_lift
  refine key (a + 1) (add_comm a 1) _ (SimplexCategory.δ 0) (fun i => ?_) (fun i => ?_) w
  · fin_cases i <;> rfl
  · simp [SimplexCategory.δ, add_comm]

/-- The first arrow of a chain and the chain of the others are jointly a levelwise weak
equivalence. -/
theorem isWeakEquivalence_lift_firstEdge (hY : IsNFoldSegal Y) (y : Y.Obj) (a : ℕ)
    (K : (Fin (n + 1) → SimplexCategory)ᵒᵖ) :
    IsWeakEquivalence ((lift (chainEdge y (SimplexCategory.mkOfSucc (0 : Fin (a + 1))))
      (endChainsMap y (SimplexCategory.δ (0 : Fin (a + 2))))).app K) := by
  let S : SimplicialObject SSet.{u} := Y.curry ⋙ (evaluation _ _).obj K
  have hS : IsSegalSpace S := hY.1.isSegalSpace_curry_comp_evaluation K.unop
  have := CellSeparation.kanComplex_obj (hY.curry_obj ⦋0⦌) K
  have : SSet.KanComplex ((∏ᶜ fun _ : Fin a => Y.curry.obj (op ⦋0⦌)).obj K) :=
    CellSeparation.kanComplex_obj (isNFoldSegal_power _ (hY.curry_obj ⦋0⦌) a) K
  have := hS.1 0
  have := hS.1 1
  have := hS.1 a
  have := hS.1 (a + 1)
  let b₁ : (Functor.const _).obj (Δ[0] : SSet.{u}) ⟶ Y.curry.obj (op ⦋0⦌) ⊗ Y.curry.obj (op ⦋0⦌) :=
    lift (Y.objPoint y) (Y.objPoint y)
  let e₁ : Y.curry _⦋1⦌ ⟶ Y.curry.obj (op ⦋0⦌) ⊗ Y.curry.obj (op ⦋0⦌) :=
    lift (Y.curry.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op)
    (Y.curry.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op)
  let e₂ := chainVertices Y ⦋a⦌ ≫ (powerSplit (Y.curry.obj (op ⦋0⦌)) a).hom
  let b₂ :=
    (Pi.lift fun _ : Fin (a + 1) => Y.objPoint y) ≫ (powerSplit (Y.curry.obj (op ⦋0⦌)) a).hom
  let v := chainVertices Y ⦋a + 1⦌ ≫ (baseSplit Y a).hom
  let b := (Pi.lift fun _ : Fin (a + 2) => Y.objPoint y) ≫ (baseSplit Y a).hom
  have h₁ : v ≫ lift (fst _ _) (snd _ _ ≫ fst _ _) =
      Y.curry.map (SimplexCategory.mkOfSucc (0 : Fin (a + 1))).op ≫ e₁ := by
    ext : 1 <;> simp [v, e₁, baseSplit, powerSplit, chainVertices, ← Functor.map_comp, ← op_comp,
      SimplexCategory.const_comp]
  have h₂ : v ≫ snd _ _ = Y.curry.δ 0 ≫ e₂ := by
    ext : 1
    · simp [v, e₂, baseSplit, powerSplit, chainVertices, SimplicialObject.δ, ← Functor.map_comp,
        ← op_comp, SimplexCategory.const_comp]; rfl
    · refine Pi.hom_ext _ _ fun i => ?_
      simp [v, e₂, baseSplit, powerSplit, chainVertices, SimplicialObject.δ, ← Functor.map_comp,
        ← op_comp, SimplexCategory.const_comp]; rfl
  have hb₁ : b ≫ lift (fst _ _) (snd _ _ ≫ fst _ _) = 𝟙 _ ≫ b₁ := by
    ext : 1 <;> simp [b, b₁, baseSplit, powerSplit]
  have hb₂ : b ≫ snd _ _ = 𝟙 _ ≫ b₂ := by
    ext : 1
    · simp [b, b₂, baseSplit, powerSplit]
    · refine Pi.hom_ext _ _ fun i => ?_
      simp [b, b₂, baseSplit, powerSplit]
  let L₁ : hoPullbackFunctor v b ⟶ Y.homSpace y y :=
    hoPullbackFunctor.map (Y.curry.map (SimplexCategory.mkOfSucc (0 : Fin (a + 1))).op) (𝟙 _)
      (lift (fst _ _) (snd _ _ ≫ fst _ _)) h₁ hb₁
  let L₂ : hoPullbackFunctor v b ⟶ hoPullbackFunctor e₂ b₂ :=
    hoPullbackFunctor.map (Y.curry.δ 0) (𝟙 _) (snd _ _) h₂ hb₂
  have hv : chainVertices Y ⦋a + 1⦌ ≫ (baseSplit Y a).hom = 𝟙 _ ≫ v := (Category.id_comp _).symm
  have hb : (Pi.lift fun _ : Fin (a + 2) => Y.objPoint y) ≫ (baseSplit Y a).hom = 𝟙 _ ≫ b :=
    (Category.id_comp _).symm
  have he₂ : chainVertices Y ⦋a⦌ ≫ (powerSplit (Y.curry.obj (op ⦋0⦌)) a).hom = 𝟙 _ ≫ e₂ :=
    (Category.id_comp _).symm
  have hp₂ : (Pi.lift fun _ : Fin (a + 1) => Y.objPoint y) ≫
      (powerSplit (Y.curry.obj (op ⦋0⦌)) a).hom = 𝟙 _ ≫ b₂ := (Category.id_comp _).symm
  let I : endChainSpace Y y ⦋a + 1⦌ ⟶ hoPullbackFunctor v b :=
    hoPullbackFunctor.map (𝟙 _) (𝟙 _) (baseSplit Y a).hom hv hb
  let J : endChainSpace Y y ⦋a⦌ ⟶ hoPullbackFunctor e₂ b₂ :=
    hoPullbackFunctor.map (𝟙 _) (𝟙 _) (powerSplit (Y.curry.obj (op ⦋0⦌)) a).hom he₂ hp₂
  have hI : IsIso (I.app K) := hoPullback.isIso_map _ _ _
    (congrArg (fun t => NatTrans.app t K) hv) (congrArg (fun t => NatTrans.app t K) hb)
  have hJ : IsIso (J.app K) := hoPullback.isIso_map _ _ _
    (congrArg (fun t => NatTrans.app t K) he₂) (congrArg (fun t => NatTrans.app t K) hp₂)
  have hw : S.map (SimplexCategory.mkOfSucc (0 : Fin (a + 1))).op ≫ (e₁.app K ≫ snd _ _) =
      S.δ (0 : Fin (a + 2)) ≫ (e₂.app K ≫ fst _ _) := by
    have h := congrArg (fun t => NatTrans.app t K)
      (show Y.curry.map (SimplexCategory.mkOfSucc (0 : Fin (a + 1))).op ≫ e₁ ≫ snd _ _ =
          Y.curry.δ 0 ≫ e₂ ≫ fst _ _ by
        rw [← reassoc_of% h₁, ← reassoc_of% h₂, lift_snd])
    exact h
  have hweak : IsWeakEquivalence (lift (L₁.app K) (L₂.app K)) :=
    isWeakEquivalence_lift_hoPullback_map_of_hoPullback_lift
      (isWeakEquivalence_lift_first S hS a (congrArg (fun t => NatTrans.app t K)
          (show Y.curry.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op = e₁ ≫ snd _ _ from
            (lift_snd _ _).symm))
        (congrArg (fun t => NatTrans.app t K)
          (show Y.curry.map (SimplexCategory.const ⦋0⦌ ⦋a⦌ 0).op = e₂ ≫ fst _ _ by
            simp [e₂, powerSplit, chainVertices])) hw)
      (congrArg (fun t => NatTrans.app t K) h₁) (congrArg (fun t => NatTrans.app t K) h₂)
      (congrArg (fun t => NatTrans.app t K) hb₁) (congrArg (fun t => NatTrans.app t K) hb₂)
  have e₁' : chainEdge y (SimplexCategory.mkOfSucc (0 : Fin (a + 1))) = I ≫ L₁ := by
    refine (hoPullbackFunctor.map_comp _ _ _ _ _ _ _ _ _ _).trans ?_
    refine Eq.trans ?_ (hoPullbackFunctor.map_comp _ _ _ _ _ _ _ _ _ _).symm
    refine hoPullbackFunctor.map_congr _ _ ?_ rfl ?_
    · exact (Category.comp_id _).trans (Category.id_comp _).symm
    · ext : 1 <;> simp [baseSplit, powerSplit]
  have e₂' : endChainsMap y (SimplexCategory.δ (0 : Fin (a + 2))) ≫ J = I ≫ L₂ := by
    refine (hoPullbackFunctor.map_comp _ _ _ _ _ _ _ _ _ _).trans ?_
    refine Eq.trans ?_ (hoPullbackFunctor.map_comp _ _ _ _ _ _ _ _ _ _).symm
    refine hoPullbackFunctor.map_congr _ _ ?_ rfl ?_
    · exact (Category.comp_id _).trans (Category.id_comp _).symm
    · ext : 1
      · simp [baseSplit, powerSplit]; rfl
      · refine Pi.hom_ext _ _ fun i => ?_
        simp [baseSplit, powerSplit]; rfl
  have h := (isWeakEquivalence_of_isIso (I.app K)).comp (hweak.comp
    (isWeakEquivalence_of_isIso (𝟙 _ ⊗ₘ inv (J.app K))))
  have he : (lift (chainEdge y (SimplexCategory.mkOfSucc (0 : Fin (a + 1))))
      (endChainsMap y (SimplexCategory.δ (0 : Fin (a + 2))))).app K =
      I.app K ≫ lift (L₁.app K) (L₂.app K) ≫ (𝟙 _ ⊗ₘ inv (J.app K)) := by
    change lift ((chainEdge y (SimplexCategory.mkOfSucc (0 : Fin (a + 1)))).app K)
      ((endChainsMap y (SimplexCategory.δ (0 : Fin (a + 2)))).app K) = _
    rw [lift_map, comp_lift, Category.comp_id, e₁', NatTrans.comp_app]
    congr 1
    rw [← Category.assoc, ← NatTrans.comp_app, ← e₂', NatTrans.comp_app, Category.assoc,
      IsIso.hom_inv_id, Category.comp_id]
  rw [he]
  exact h

/-- Chains of length zero are contractible: they map to the point by levelwise weak
equivalences. -/
theorem isWeakEquivalence_toPoint_endChainSpace_zero (y : Y.Obj)
    (K : (Fin (n + 1) → SimplexCategory)ᵒᵖ) :
    IsWeakEquivalence ((toPoint (endChainSpace Y y ⦋0⦌)).app K) := by
  have : IsIso (chainVertices Y ⦋0⦌) := by
    have h : Y.curry.map (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op = 𝟙 _ := by
      rw [show SimplexCategory.const ⦋0⦌ ⦋0⦌ 0 = 𝟙 _ from Subsingleton.elim _ _, op_id,
        Y.curry.map_id]
    refine ⟨Pi.π _ 0, ?_, ?_⟩
    · exact (Pi.lift_π _ _).trans h
    · refine Pi.hom_ext _ _ fun i => ?_
      fin_cases i
      simp [chainVertices]
  have : IsIso ((chainVertices Y ⦋0⦌).app K) := inferInstance
  exact (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _ :
      (toPoint (endChainSpace Y y ⦋0⦌)).app K =
        hoPullback.snd ((chainVertices Y ⦋0⦌).app K) _) ▸
    isWeakEquivalence_hoPullback_snd_of_isIso _ _

/-- So do they to the square of the point. -/
theorem isWeakEquivalence_lift_toPoint (y : Y.Obj) (K : (Fin (n + 1) → SimplexCategory)ᵒᵖ) :
    IsWeakEquivalence ((lift (toPoint (endChainSpace Y y ⦋0⦌)) (toPoint _)).app K) := by
  rw [show (lift (toPoint (endChainSpace Y y ⦋0⦌)) (toPoint _)).app K =
    (toPoint (endChainSpace Y y ⦋0⦌)).app K ≫ lift (𝟙 _) (𝟙 _) from
      ((comp_lift _ _ _).trans (by rw [Category.comp_id]; rfl)).symm]
  have : IsIso (lift (𝟙 (Δ[0] : SSet.{u})) (𝟙 _)) :=
    ⟨fst _ _, lift_fst _ _, by
      ext : 1 <;> exact SSet.stdSimplex.isTerminalObj₀.hom_ext _ _⟩
  exact (isWeakEquivalence_toPoint_endChainSpace_zero y K).comp
    (@isWeakEquivalence_of_isIso _ _ _ this)

/-- The chains of endomorphisms in a complete fold Segal space form complete fold Segal
spaces. -/
theorem isCompleteNFoldSegal_endChainSpace (hY : IsCompleteNFoldSegal Y) (y : Y.Obj) (a : ℕ) :
    IsCompleteNFoldSegal (endChainSpace Y y ⦋a⦌) :=
  have h := isNFoldSegal_endChainSpace hY.1 y ⦋a⦌
  ⟨h, fun k => CellSeparation.kanComplex_obj h (op k),
    fun i => satisfiesCSS_endChainSpace (hY.2.2 i.succ) y ⦋a⦌⟩

end HigherFusion

end
