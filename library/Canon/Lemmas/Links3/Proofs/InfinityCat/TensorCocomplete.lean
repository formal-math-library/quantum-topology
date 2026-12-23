/-
Small colimits preserved by the tensor product of a symmetric monoidal quasicategory.
-/
import Canon.Bridge.Proofs.InfinityCat.GoodBridge.Straightened
import Canon.Bridge.Proofs.InfinityCat.RelativeNerveComposite.Good
import Canon.Lemmas.FoundationalLemmas.SiftedComplete.Binary
import Canon.Lemmas.InfinityCat.SupSquare
import Canon.Other.Proofs.Lemmas.HigherCategory.Quasicategory.SegalColimits

/-!
# Small colimits preserved by a tensor product

The proofs give a symmetric monoidal quasicategory as a diagram over finite pointed sets, and call
it cocomplete when it has small colimits and tensoring with an object preserves them.  The official
notion is a map `q` to the nerve of finite pointed sets, and asks every operation of `q` to preserve
colimits in each variable.  When the values of the diagram are equivalent to the fibres of `q`, the
two agree: the operations with more than two variables reduce to the tensor product of two, and a
cocone that is constant in one variable, up to equivalence, is a cocone in the other variable
tensored with an object.

## Main results

* `Published3.Links.TensorCocomplete.isTensorCocomplete_iff_of_comparison`: the comparison.
* `Published3.Links.TensorCocomplete.isTensorCocomplete_symmetricMonoidal_iff`: the diagram of a
  symmetric monoidal infinity-category.
-/

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
open InfinityCat
open SSet hiding core IsColimitCocone

namespace Published3.Links.TensorCocomplete

/-- A variable of a pair, the other one being fixed at a vertex. -/
noncomputable abbrev slot (X : SSet.{u}) (i : Fin 2) (v : X _⦋0⦌) : X ⟶ X ⊗ X :=
  lift (if i = 0 then 𝟙 X else SSet.const v) (if i = 1 then 𝟙 X else SSet.const v)

section Contraction

variable {K X Y : SSet.{u}}

/-- A cylinder in the core that ends at a constant map, contracted to its end. -/
theorem exists_contraction {k : K ⊗ Δ[1] ⟶ X} {z : X _⦋0⦌} (hk : ι₁ ≫ k = SSet.const z)
    (hc : Subcomplex.range k ≤ SSet.core X) :
    ∃ H : Homotopy k (SSet.const z), H.IsInvertible ∧ ι₁ ▷ Δ[1] ≫ H.h = SSet.const z := by
  let m : (K ⊗ Δ[1]) ⊗ Δ[1] ⟶ Δ[1] ⊗ Δ[1] := snd _ _ ▷ Δ[1]
  let c : (K ⊗ Δ[1]) ⊗ Δ[1] ⟶ K ⊗ Δ[1] := lift (fst _ _ ≫ fst _ _) (m ≫ supSquare)
  have h₀ : ι₀ ≫ c = 𝟙 (K ⊗ Δ[1]) := by
    refine CartesianMonoidalCategory.hom_ext _ _ (by simp [c])
      (Eq.trans ?_ (lift_const_zero_supSquare (snd K Δ[1])))
    rw [Category.assoc, lift_snd, ← Category.assoc]
    exact congrArg (· ≫ supSquare) (CartesianMonoidalCategory.hom_ext _ _ (by simp [m])
      (by simp [m]))
  have h₁ : ι₁ ≫ c = fst _ _ ≫ ι₁ := by
    refine CartesianMonoidalCategory.hom_ext _ _ (by simp [c])
      (Eq.trans ?_ (lift_const_one_supSquare (snd K Δ[1])))
    rw [Category.assoc, lift_snd, ← Category.assoc]
    exact congrArg (· ≫ supSquare) (CartesianMonoidalCategory.hom_ext _ _ (by simp [m])
      (by simp [m]))
  have h₂ : ι₁ ▷ Δ[1] ≫ c = fst _ _ ≫ ι₁ := by
    refine CartesianMonoidalCategory.hom_ext _ _ (by simp [c])
      (Eq.trans ?_ (lift_one_const_supSquare (snd K Δ[1])))
    rw [Category.assoc, lift_snd, ← Category.assoc]
    exact congrArg (· ≫ supSquare) (CartesianMonoidalCategory.hom_ext _ _ (by simp [m])
      (by simp [m]))
  have hc' : Subcomplex.range (c ≫ k) ≤ SSet.core X := by
    refine le_trans ?_ hc
    rintro m _ ⟨a, rfl⟩
    exact ⟨c.app m a, rfl⟩
  refine ⟨Homotopy.ofCylinder (c ≫ k) (by rw [← Category.assoc, h₀, Category.id_comp])
    (by rw [← Category.assoc, h₁, Category.assoc, hk, comp_const]), fun x => ?_, ?_⟩
  · exact isEquivalenceEdge_of_edge_eq (e := Edge.mk' _) rfl
      (isEquivalenceEdge_app_of_range_le_core hc' ((Edge.id x).edge, stdSimplex.objMk₁ 1))
  · show ι₁ ▷ Δ[1] ≫ c ≫ k = _
    rw [← Category.assoc, h₂, Category.assoc, hk, comp_const]

/-- In a pair of cylinders one of which lies in the core, that one may be replaced by the constant
map at its end. -/
theorem isColimitCylinder_slot_iff [Quasicategory X] [Quasicategory Y] (T : X ⊗ X ⟶ Y)
    {f : Fin 2 → (K ⊗ Δ[1] ⟶ X)} {x : Fin 2 → X _⦋0⦌} (hf : ∀ i, ι₁ ≫ f i = SSet.const (x i))
    {i j : Fin 2} (hij : i ≠ j) (hi : Subcomplex.range (f i) ≤ SSet.core X) :
    IsColimitCylinder (lift (f 0) (f 1) ≫ T) (T.app _ (x 0, x 1)) ↔
      IsColimitCylinder (f j ≫ slot X j (x i) ≫ T) ((slot X j (x i) ≫ T).app _ (x j)) := by
  obtain ⟨H, hH, hH₁⟩ := exists_contraction (hf i) hi
  let g (l : Fin 2) : (K ⊗ Δ[1]) ⊗ Δ[1] ⟶ X := if l = i then H.h else fst _ _ ≫ f l
  have g₀ (l : Fin 2) : ι₀ ≫ g l = f l := by
    by_cases h : l = i
    · subst h
      simp [g]
    · simp [g, h]
  have g₁ : ι₁ ≫ lift (g 0) (g 1) = f j ≫ slot X j (x i) := by
    fin_cases i <;> fin_cases j <;> simp [g] at hij ⊢
  have gc (l : Fin 2) : ι₁ ▷ Δ[1] ≫ g l = SSet.const (x l) := by
    by_cases h : l = i
    · subst h
      simp [g, hH₁]
    · simp [g, h, hf]
  let P : Homotopy (lift (f 0) (f 1)) (f j ≫ slot X j (x i)) :=
    Homotopy.ofCylinder (lift (g 0) (g 1)) (by rw [comp_lift, g₀, g₀]) g₁
  have ge (l : Fin 2) (a : (K ⊗ Δ[1]) _⦋0⦌) : IsEquivalenceEdge_o
      (Edge.mk' ((g l).app _ ((Edge.id a).edge, stdSimplex.objMk₁ 1))) := by
    by_cases h : l = i
    · subst h
      exact isEquivalenceEdge_of_edge_eq (e := H.track a) (by simp [g, Homotopy.track]) (hH a)
    · exact isEquivalenceEdge_of_edge_eq (e := (Homotopy.constant (f l)).track a)
        (by simp [g, h, Homotopy.track, Homotopy.constant]) (Homotopy.isInvertible_constant (f l) a)
  have hP : P.IsInvertible := fun a => isEquivalenceEdge_of_edge_eq (e := Edge.mk' _) rfl
    ((isEquivalenceEdge_iff_of_bijective bijective_boolProj _).2 fun b => by
      cases b
      exacts [ge 1 a, ge 0 a])
  have hz : (slot X j (x i)).app _ (x j) = (x 0, x 1) := by
    fin_cases i <;> fin_cases j <;> simp at hij ⊢
    · exact Prod.ext (const_app_vertex_o _ _) rfl
    · exact Prod.ext rfl (const_app_vertex_o _ _)
  rw [show (slot X j (x i) ≫ T).app _ (x j) = T.app _ (x 0, x 1) from congrArg (T.app _) hz,
    ← Category.assoc (f j)]
  refine IsColimitCylinder.iff_of_homotopy (P.postcomp T) (hP.postcomp T) (Edge.id _)
    ⟨.invStructId _⟩ ?_
  rw [Edge.id_edge, ← yonedaEquiv_const_edge, Equiv.symm_apply_apply, comp_const]
  show ι₁ ▷ Δ[1] ≫ lift (g 0) (g 1) ≫ T = _
  rw [← Category.assoc, comp_lift, gc, gc]
  exact const_comp ((x 0, x 1) : (X ⊗ X : SSet.{u}) _⦋0⦌) T

end Contraction

/-- An object of the target of an equivalence is equivalent to the image of one of the source. -/
theorem exists_vertex_equivalent {X Y : SSet.{u}} {f : X ⟶ Y} (hf : IsCategoricalEquivalence_o f)
    (y : Y _⦋0⦌) : ∃ x : X _⦋0⦌, ∀ A : SSet.{u},
      AreEquivalentMaps (SSet.const x ≫ f : A ⟶ Y) (SSet.const y) := by
  obtain ⟨s, hs⟩ := hf.exists_areEquivalentMaps (SSet.const y : (Δ[0] : SSet.{u}) ⟶ Y)
  obtain ⟨x, rfl⟩ := SSet.yonedaEquiv.symm.surjective s
  rw [SSet.yonedaEquiv_symm_zero] at hs
  refine ⟨x, fun A => ?_⟩
  have := hs.precomp (stdSimplex.isTerminalObj₀.from A)
  rwa [comp_const, ← Category.assoc, comp_const] at this

/-- Compatibility with colimits of a shape, for the tensor product alone. -/
theorem isCompatibleWithColimitsOfShape_iff_slot {C : SymmetricMonoidalInfinityCategory.{u}}
    {T : (underlying C.proj : SSet.{u}) ⊗ (underlying C.proj : SSet.{u}) ⟶ underlying C.proj}
    (hT : C.IsTensorProduct T) (K : SSet.{u}) :
    IsCompatibleWithColimitsOfShape K (𝟙 _) C.proj ↔
      HasColimitsOfShape K (underlying C.proj : SSet.{u}) ∧
        ∀ (i : Fin 2) v, PreservesColimitsOfShape K (slot _ i v ≫ T) := by
  refine ⟨fun h => ⟨((isCompatibleWithColimitsOfShape_id_iff K C.proj).1 h).1, fun i v =>
    FoundationalLemmas.preservesColimitsOfShape_slice_of_isCompatible hT h v i⟩, fun ⟨h, hs⟩ =>
    (isCompatibleWithColimitsOfShape_id_iff K C.proj).2 ⟨h, fun n i W G hG => ?_⟩⟩
  obtain ⟨A, F, L, hA, hF, rfl, hi, hj⟩ := hG
  exact FoundationalLemmas.preservesColimitsOfShape_fold hT (hs 0) (hs 1) hF hA i (P := 𝟙 _)
    (fun h x hh => by simpa using hh) hi fun j hj' => ⟨W ⟨j, hj'⟩, hj ⟨j, hj'⟩⟩

section Comparison

variable {V : SSet.{u + 1}} {q : V ⟶ NFin.{u + 1}} (hq : IsSymmetricMonoidal q)
  (S : Canon.SymmetricMonoidalQuasicategory.{u + 1})
  (ε : ∀ m, S.diagram.obj (Canon.SegalGamma.mk m) ⟶ (fibre q (NFin.pt m) : SSet.{u + 1}))
  (hε : ∀ m, IsCategoricalEquivalence_o (ε m))
  (hnat : ∀ {m k} (g : Canon.SegalGamma.mk m ⟶ Canon.SegalGamma.mk k)
    (F : (fibre q (NFin.pt m) : SSet.{u + 1}) ⟶ fibre q (NFin.pt k)),
    IsAssociatedFunctor q (nerve.edgeMk (g.toFun : FinPtd.of m ⟶ FinPtd.of k)) F →
      AreNaturallyEquivalent (S.diagram.map g ≫ ε k) (ε m ≫ F))

include hnat in
/-- The two tensor products correspond. -/
theorem exists_isTensorProduct :
    ∃ T, (⟨V, q, hq⟩ : SymmetricMonoidalInfinityCategory).IsTensorProduct T ∧
      AreEquivalentMaps (S.tensor ≫ ε 1)
        (lift (S.projMap 0 ≫ ε 1) (S.projMap 1 ≫ ε 1) ≫ T) := by
  obtain ⟨T, F, G, hF, hG, hT⟩ :=
    FoundationalLemmas.exists_isTensorProduct (⟨V, q, hq⟩ : SymmetricMonoidalInfinityCategory)
  have := hq.isCoCartesianFibration.1
  have : Quasicategory (fibre q (NFin.pt 1) : SSet.{u + 1}) := quasicategory_fibre q _
  refine ⟨T, ⟨F, G, hF, hG, hT⟩, AreNaturallyEquivalent.areEquivalentMaps ?_⟩
  have h₀ := hnat (Canon.SegalGamma.proj 2 0) (G 0) (hG 0)
  have h₁ := hnat (Canon.SegalGamma.proj 2 1) (G 1) (hG 1)
  have h₂ := hnat ⟨fun _ => some 0⟩ F hF
  refine (h₂.trans (hT.comp_left (ε 2))).trans ?_
  rw [← Category.assoc, comp_lift]
  exact (h₀.symm.prod_lift h₁.symm).comp_right T

include hq hε hnat in
/-- **Cocomplete symmetric monoidal quasicategories.** A symmetric monoidal quasicategory has small
colimits, preserved by tensoring with any object, exactly when the symmetric monoidal
infinity-category with equivalent values is compatible with the colimits of every small shape. -/
theorem isTensorCocomplete_iff_of_comparison :
    S.IsTensorCocomplete ↔ ∀ K : SSet.{u},
      IsCompatibleWithColimitsOfShape (SSet.uliftFunctor.{u + 1}.obj K) (𝟙 _) q := by
  have := hq.isCoCartesianFibration.1
  have : Quasicategory (fibre q (NFin.pt 1) : SSet.{u + 1}) := quasicategory_fibre q _
  have := S.isQuasicategory
  obtain ⟨T, hT, hTS⟩ := exists_isTensorProduct hq S ε hnat
  constructor
  · intro h K
    -- every diagram has a colimit in the image of the comparison
    have lifts (d : SSet.uliftFunctor.{u + 1}.obj K ⟶ (fibre q (NFin.pt 1) : SSet.{u + 1})) :
        ∃ (d₀ : SSet.uliftFunctor.{u + 1}.obj K ⟶ S.underlying) (z : S.underlying _⦋0⦌)
          (H : Homotopy d₀ (SSet.const z)), AreEquivalentMaps (d₀ ≫ ε 1) d ∧
            IsColimitCylinder H.h z := by
      obtain ⟨d₀, hd⟩ := (hε 1).exists_areEquivalentMaps d
      obtain ⟨η, hη⟩ := h.hasColimit K d₀
      obtain ⟨H, hH⟩ := coconeSpace_o.exists_ofHomotopy_eq η
      exact ⟨d₀, _, H, hd, (isColimitCylinder_iff H).2 (by rw [hH]; exact hη)⟩
    refine (isCompatibleWithColimitsOfShape_iff_slot hT _).2 ⟨fun d => ?_, fun i v k x hk => ?_⟩
    · obtain ⟨d₀, z, H, hd, hH⟩ := lifts d
      obtain ⟨k, x, hk, hc⟩ := exists_isColimitCylinder_congr hd (k := H.h ≫ ε 1)
        (by rw [← Category.assoc, H.h₀])
        ((isColimitCylinder_comp_iff_of_isCategoricalEquivalence (hε 1) H.h₁).2 hH)
      exact ⟨k, x, hk, isColimitCocone_iff_isColimitCylinder.2 hc⟩
    · obtain ⟨d₀, z, H, hd, hH⟩ := lifts (ι₀ ≫ k)
      have hH' := (isColimitCylinder_comp_iff_of_isCategoricalEquivalence (hε 1) H.h₁).2 hH
      refine isColimitCocone_iff_isColimitCylinder.2 (((PreservesColimitOf.of_isColimitCylinder
        (k := H.h ≫ ε 1) (by rw [← Category.assoc, H.h₀]) hH' ?_).congr_diagram hd) k x rfl
          (isColimitCocone_iff_isColimitCylinder.1 hk))
      -- the other variable is fixed at an object of the quasicategory
      obtain ⟨y, hy⟩ := exists_vertex_equivalent (hε 1) v
      obtain ⟨L, hL⟩ := S.exists_proj_equivalent fun l : Fin 2 =>
        if l = i then 𝟙 S.underlying else SSet.const y
      have key := h.preservesColimit K (1 - i) i (by omega) (d₀ ≫ L) (L.app _ z)
        (H.toConstPostcomp L) ?_ ?_
      · have hl (l : Fin 2) : AreNaturallyEquivalent (L ≫ S.projMap l ≫ ε 1)
            (if l = i then ε 1 else SSet.const v) := by
          refine areNaturallyEquivalent_of_areEquivalentMaps ?_
          have := (hL l).postcomp (ε 1)
          rw [Category.assoc] at this
          refine this.trans ?_
          split_ifs
          · rw [Category.id_comp]
            exact .refl _
          · exact hy _
        have e : AreEquivalentMaps (L ≫ S.tensor ≫ ε 1) (ε 1 ≫ slot _ i v ≫ T) := by
          have := (((hl 0).prod_lift (hl 1)).comp_right T).areEquivalentMaps
          rw [← comp_lift, Category.assoc] at this
          refine ((hTS.precomp L).trans this).trans (.of_eq ?_)
          rw [← Category.assoc]
          congr 1
          fin_cases i <;> simp
        have k₁ := (isColimitCylinder_comp_iff_of_isCategoricalEquivalence (hε 1) ?_).2
          ((isColimitCylinder_comp_iff (H.toConstPostcomp L) S.tensor).2 key)
        · exact (IsColimitCylinder.comp_iff_of_equivalent H.h₁ e).1 k₁
        · show ι₁ ≫ (H.toConstPostcomp L).h ≫ S.tensor = _
          rw [← Category.assoc, (H.toConstPostcomp L).h₁, const_comp]
      · have := (hL (1 - i)).precomp H.h
        rw [if_neg (by omega), comp_const, ← Category.assoc] at this
        exact this.range_le_core
      · refine (isColimitCylinder_comp_iff (H.toConstPostcomp L) _).1 ?_
        have := (IsColimitCylinder.comp_iff_of_equivalent H.h₁ (hL i)).2 (by
          rw [if_pos rfl]
          simpa using hH)
        rwa [← Category.assoc] at this
  · intro h
    refine ⟨fun K d => ?_, fun K i j hij d w θ hi hj => ?_⟩
    · obtain ⟨k, z, rfl, hk⟩ := exists_isColimitCylinder_of_comparison hq S ε hε (h K) d
      obtain ⟨H, -, hH⟩ := hk.exists_homotopy
      exact ⟨_, hH⟩
    · have hk (g : S.diagram.obj (Canon.SegalGamma.mk 2) ⟶ S.underlying) :
          ι₁ ≫ θ.h ≫ g = SSet.const (g.app _ w) := by
        rw [← Category.assoc, θ.h₁, const_comp]
      refine (isColimitCylinder_comp_iff θ S.tensor).1
        ((isColimitCylinder_comp_iff_of_isCategoricalEquivalence (hε 1) (hk _)).1 ?_)
      rw [Category.assoc]
      refine (IsColimitCylinder.comp_iff_of_equivalent θ.h₁ hTS).2 ?_
      let f (l : Fin 2) := (θ.h ≫ S.projMap l) ≫ ε 1
      let x (l : Fin 2) := (ε 1).app _ ((S.projMap l).app _ w)
      have hf (l : Fin 2) : ι₁ ≫ f l = SSet.const (x l) := by
        rw [← Category.assoc, hk, const_comp]
      have hc : Subcomplex.range (f i) ≤ SSet.core _ := by
        rintro m _ ⟨a, rfl⟩ φ
        refine isEquivalenceEdge_of_edge_eq (e := (Edge.mk' _).map (ε 1)) ?_
          ((hi _ ⟨a, rfl⟩ φ).map fun J => J.map _)
        exact NatTrans.naturality_apply (ε 1) φ.op _
      have hx : IsColimitCylinder (f j) (x j) :=
        (isColimitCylinder_comp_iff_of_isCategoricalEquivalence (hε 1) (hk _)).2
          ((isColimitCylinder_comp_iff θ _).2 hj)
      have key := ((isCompatibleWithColimitsOfShape_iff_slot hT _).1 (h K)).2 j (x i) (f j) (x j)
        (isColimitCocone_iff_isColimitCylinder.2 hx)
      exact (isColimitCylinder_slot_iff T hf hij hc).2
        (isColimitCocone_iff_isColimitCylinder.1 key)

end Comparison

/-- The diagram of a symmetric monoidal infinity-category has small colimits, preserved by tensoring
with any object, exactly when the infinity-category is compatible with the colimits of every small
shape. -/
theorem isTensorCocomplete_symmetricMonoidal_iff {V : SSet.{u + 1}} {q : V ⟶ NFin.{u + 1}}
    (hq : IsSymmetricMonoidal q) :
    (Rectification.symmetricMonoidal hq).IsTensorCocomplete ↔ ∀ K : SSet.{u},
      IsCompatibleWithColimitsOfShape (SSet.uliftFunctor.{u + 1}.obj K) (𝟙 _) q :=
  isTensorCocomplete_iff_of_comparison hq _ (fun m => Rectification.evalFibre q (FinPtd.of m))
    (Rectification.comparison_straighten hq).1 (Rectification.comparison_straighten hq).2

end Published3.Links.TensorCocomplete
