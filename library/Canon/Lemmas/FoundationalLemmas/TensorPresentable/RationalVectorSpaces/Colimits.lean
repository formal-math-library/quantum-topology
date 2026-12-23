import Canon.Lemmas.FoundationalLemmas.TensorPresentable.RationalVectorSpaces.Monoidal
import Canon.Lemmas.InfinityCat.NerveSlice
import Canon.Lemmas.SSet.ColimitCoconeNerveCat
import Canon.Lemmas.SSet.CommaNerveCat
import Canon.Lemmas.SSet.CountableTypeColimit
import Mathlib.Algebra.Module.Shrink
import Mathlib.LinearAlgebra.DFinsupp
import Mathlib.Logic.Small.List

/-!
# Small colimits of rational vector spaces in the nerve

A small diagram in the nerve of the category of vector spaces over `ℚ` has as colimit the
quotient of the sum of its values by the relations of its edges, and the tensor product over `ℚ`
with a fixed space preserves these colimits.

## Main results

* `RatVect.exists_isColimitCocone`: small diagrams have colimits.
* `RatVect.exists_push_eq_zero`: over a shape with null homotopic finite diagrams, a vector
  killed in the colimit is killed along an edge.
* `RatVect.preservesColimitsOfShape_tensorWith`: the tensor product preserves colimits.
-/

open CategoryTheory Simplicial SSet InfinityCat Opposite PiTensorProduct
open MonoidalCategory CartesianMonoidalCategory
open scoped TensorProduct

noncomputable section

namespace FoundationalLemmas.TensorPresentable.RatVect

section Diagram

variable {K : SSet.{1}} (p : K ⟶ nerve Vect)

/-- The space at a vertex of a diagram. -/
abbrev at₀ (k : K _⦋0⦌) : Type :=
  ((nerveEquiv (p.app (op ⦋0⦌) k) : Vect) : Type)

/-- The linear map along an edge of a diagram. -/
abbrev along {k l : K _⦋0⦌} (e : Edge k l) : at₀ p k →ₗ[ℚ] at₀ p l :=
  (nerve.homEquiv (e.map p)).hom

open scoped Classical in
/-- The relations that identify a vector with its images along the edges. -/
def relations : Submodule ℚ (Π₀ k, at₀ p k) :=
  Submodule.span ℚ {z | ∃ (k l : K _⦋0⦌) (e : Edge k l) (x : at₀ p k),
    z = DFinsupp.single k x - DFinsupp.single l (along p e x)}

variable [Small.{0} (K _⦋0⦌)]

open scoped Classical in
/-- The quotient of the sum of the values of a small diagram is small. -/
instance small_quotient : Small.{0} ((Π₀ k, at₀ p k) ⧸ relations p) := by
  refine small_of_surjective (f := fun l : List (Σ k, at₀ p k) =>
    (relations p).mkQ (l.map fun t => DFinsupp.single t.1 t.2).sum) fun z => ?_
  obtain ⟨z, rfl⟩ := (relations p).mkQ_surjective z
  induction z using DFinsupp.induction with
  | h0 => exact ⟨[], rfl⟩
  | ha k x z _ _ ih =>
    obtain ⟨l, hl⟩ := ih
    exact ⟨⟨k, x⟩ :: l, by simp only [List.map_cons, List.sum_cons, map_add, hl]⟩

/-- The colimit of a small diagram. -/
def colim : Vect :=
  ModuleCat.of ℚ (Shrink.{0} ((Π₀ k, at₀ p k) ⧸ relations p))

open scoped Classical in
/-- The legs of the colimit. -/
def leg (k : K _⦋0⦌) : nerveEquiv (p.app (op ⦋0⦌) k) ⟶ colim p :=
  ModuleCat.ofHom ((Shrink.linearEquiv ℚ _).symm.toLinearMap ∘ₗ (relations p).mkQ ∘ₗ
    DFinsupp.lsingle (R := ℚ) (M := at₀ p) k)

/-- The legs commute with the edges. -/
theorem comp_leg {k l : K _⦋0⦌} (e : Edge k l) :
    nerve.homEquiv (e.map p) ≫ leg p l = leg p k := by
  classical
  refine ModuleCat.hom_ext (LinearMap.ext fun x => congrArg (Shrink.linearEquiv ℚ _).symm
    ((Submodule.Quotient.eq _).2 (show DFinsupp.single k x - DFinsupp.single l (along p e x) ∈
      relations p from Submodule.subset_span ⟨k, l, e, x, ?_⟩)).symm)
  congr!

/-- A compatible family factors uniquely through the legs. -/
theorem existsUnique_desc (b : Vect) (β : ∀ k : K _⦋0⦌, nerveEquiv (p.app (op ⦋0⦌) k) ⟶ b)
    (hβ : ∀ {k l : K _⦋0⦌} (e : Edge k l), nerve.homEquiv (e.map p) ≫ β l = β k) :
    ∃! f : colim p ⟶ b, ∀ k, leg p k ≫ f = β k := by
  classical
  let Φ : (Π₀ k, at₀ p k) →ₗ[ℚ] b := DFinsupp.lsum ℕ fun k => (β k).hom
  have hΦ : ∀ k (x : at₀ p k), Φ (DFinsupp.single k x) = (β k).hom x := fun k x =>
    DFinsupp.lsum_single _ _ k x
  have hker : relations p ≤ LinearMap.ker Φ := Submodule.span_le.2 fun z => by
    rintro ⟨k, l, e, x, rfl⟩
    rw [SetLike.mem_coe, LinearMap.mem_ker, map_sub, hΦ, hΦ, sub_eq_zero]
    exact (ConcreteCategory.congr_hom (hβ e) x).symm
  refine ⟨ModuleCat.ofHom ((relations p).liftQ Φ hker ∘ₗ (Shrink.linearEquiv ℚ _).toLinearMap),
    fun k => ModuleCat.hom_ext (LinearMap.ext fun x => ?_), fun g hg => ModuleCat.hom_ext ?_⟩
  · refine (congrArg ((relations p).liftQ Φ hker)
      ((Shrink.linearEquiv ℚ _).apply_symm_apply _)).trans ?_
    exact hΦ k x
  · refine LinearMap.ext fun z => ?_
    obtain ⟨z, rfl⟩ := (Shrink.linearEquiv ℚ _).symm.surjective z
    obtain ⟨z, rfl⟩ := (relations p).mkQ_surjective z
    refine Eq.trans ?_ (congrArg ((relations p).liftQ Φ hker)
      ((Shrink.linearEquiv ℚ _).apply_symm_apply _)).symm
    change (g.hom ∘ₗ (Shrink.linearEquiv ℚ _).symm.toLinearMap ∘ₗ (relations p).mkQ) z = Φ z
    refine LinearMap.congr_fun (DFinsupp.lhom_ext fun k x => ?_) z
    exact (ConcreteCategory.congr_hom (hg k) x).trans (hΦ k x).symm

variable {a : Vect} (α : ∀ k : K _⦋0⦌, nerveEquiv (p.app (op ⦋0⦌) k) ⟶ a)
  (hu : ∀ (b : Vect) (β : ∀ k : K _⦋0⦌, nerveEquiv (p.app (op ⦋0⦌) k) ⟶ b),
    (∀ {k l : K _⦋0⦌} (e : Edge k l), nerve.homEquiv (e.map p) ≫ β l = β k) →
      ∃! f : a ⟶ b, ∀ k, α k ≫ f = β k)

include hu in
omit [Small.{0} (K _⦋0⦌)] in
/-- The values of a diagram span its colimit. -/
theorem iSup_range_eq_top : ⨆ k, LinearMap.range (α k).hom = ⊤ := by
  let N : Submodule ℚ a := ⨆ k, LinearMap.range (α k).hom
  have hcomp : ∀ k, α k ≫ ModuleCat.ofHom N.mkQ = 0 := fun k =>
    ModuleCat.hom_ext (LinearMap.ext fun x =>
      (Submodule.Quotient.mk_eq_zero N).2 (Submodule.mem_iSup_of_mem k ⟨x, rfl⟩))
  have h : ModuleCat.ofHom N.mkQ = 0 := (hu (ModuleCat.of ℚ (a ⧸ N)) (fun _ => 0)
    fun _ => Limits.comp_zero).unique hcomp fun _ => Limits.comp_zero
  refine eq_top_iff.2 fun z _ => (Submodule.Quotient.mk_eq_zero N).1 ?_
  exact ConcreteCategory.congr_hom h z

include hu in
/-- A vector that the colimit kills is killed along an edge, when finite diagrams in the shape
are null homotopic. -/
theorem exists_push_eq_zero
    (hK : ∀ (S : SSet.{1}) [S.Finite] (s : S ⟶ K),
      ∃ (v : K _⦋0⦌) (H : S ⊗ Δ[1] ⟶ K), ι₀ ≫ H = s ∧ ι₁ ≫ H = const v)
    {k : K _⦋0⦌} {x : at₀ p k} (hx : (α k).hom x = 0) :
    ∃ (l : K _⦋0⦌) (e : Edge k l), along p e x = 0 := by
  classical
  obtain ⟨f, hf, -⟩ := hu (colim p) (leg p) (comp_leg p)
  have hx' : (leg p k).hom x = 0 := by
    rw [← hf k]
    exact (congrArg f.hom hx).trans (map_zero _)
  obtain ⟨T, hT, hxT⟩ := Submodule.mem_span_finite_of_mem_span
    ((Submodule.Quotient.mk_eq_zero _).1
      ((Shrink.linearEquiv ℚ _).symm.map_eq_zero_iff.1 hx') :
        DFinsupp.single k x ∈ relations p)
  choose src tgt edge y hy using fun z : {z // z ∈ T} => hT z.2
  let B : Option {z // z ∈ T} → K.Subcomplex := fun o => o.elim
    (Subcomplex.range (const k : Δ[0] ⟶ K))
    fun z => Subcomplex.range (yonedaEquiv.symm (edge z).edge)
  have hB : ∀ o, SSet.Finite (B o : SSet.{1}) := by
    rintro (_ | z) <;> dsimp only [B, Option.elim] <;> infer_instance
  let R : K.Subcomplex := ⨆ o, B o
  have : SSet.Finite (R : SSet.{1}) := (finite_iSup_iff _).2 hB
  obtain ⟨v, H, h₀, h₁⟩ := hK R R.ι
  have hk : k ∈ R.obj (op ⦋0⦌) :=
    le_iSup B none _ ⟨stdSimplex.obj₀Equiv.symm 0, InitialVertex.const_app_zero _ _⟩
  let φ (l : K _⦋0⦌) : at₀ p l →ₗ[ℚ] at₀ p v :=
    if h : l ∈ R.obj (op ⦋0⦌) then along p (CommaNerveCat.toVertex H h₀ h₁ ⟨l, h⟩) else 0
  refine ⟨v, CommaNerveCat.toVertex H h₀ h₁ ⟨k, hk⟩, ?_⟩
  let Φ : (Π₀ l, at₀ p l) →ₗ[ℚ] at₀ p v := DFinsupp.lsum ℕ φ
  have hΦ : Submodule.span ℚ (T : Set (Π₀ l, at₀ p l)) ≤ LinearMap.ker Φ := by
    refine Submodule.span_le.2 fun z hz => ?_
    have he : (edge ⟨z, hz⟩).edge ∈ R.obj (op ⦋1⦌) := le_iSup B (some ⟨z, hz⟩) _
      ⟨stdSimplex.objEquiv.symm (𝟙 _), yonedaEquiv_symm_app_id _⟩
    have h₂ : src ⟨z, hz⟩ ∈ R.obj (op ⦋0⦌) :=
      (edge ⟨z, hz⟩).src_eq ▸ R.map (SimplexCategory.δ (1 : Fin 2)).op he
    have h₃ : tgt ⟨z, hz⟩ ∈ R.obj (op ⦋0⦌) :=
      (edge ⟨z, hz⟩).tgt_eq ▸ R.map (SimplexCategory.δ (0 : Fin 2)).op he
    have hz' : z = _ := hy ⟨z, hz⟩
    rw [SetLike.mem_coe, LinearMap.mem_ker, hz', map_sub, DFinsupp.lsum_single,
      DFinsupp.lsum_single, sub_eq_zero]
    simp only [φ, dif_pos h₂, dif_pos h₃]
    exact (ConcreteCategory.congr_hom (CommaNerveCat.comp_toVertex.{0, 1} p H h₀ h₁
      (r := ⟨_, h₂⟩) (r' := ⟨_, h₃⟩) (Edge.mk ⟨_, he⟩ (Subtype.ext (edge ⟨z, hz⟩).src_eq)
        (Subtype.ext (edge ⟨z, hz⟩).tgt_eq))) _).symm
  have := LinearMap.mem_ker.1 (hΦ hxT)
  rwa [DFinsupp.lsum_single, show φ k = _ from dif_pos hk] at this

end Diagram

/-- Every small diagram in the nerve of the category of vector spaces has a colimit. -/
theorem exists_isColimitCocone (K : SSet.{1}) (hK : ∀ n, Small.{0} (K.obj n))
    (p : K ⟶ nerve Vect) : ∃ c : (coconeSpace p) _⦋0⦌, SSet.IsColimitCocone c := by
  have : Small.{0} (K _⦋0⦌) := hK _
  obtain ⟨H, h₀, h₁, hl⟩ := InfinityCat.exists_cocone_of_legs.{0, 1} p (colim p) (leg p)
    (comp_leg p)
  obtain ⟨c, hc, hx⟩ := exists_coconeCylinder_eq H (nerveEquiv.symm (colim p)) h₀ h₁
  refine ⟨c, ?_⟩
  rw [isColimitCocone_nerve_iff_infinityCat.{0, 1}, hc, hx,
    InfinityCat.isColimitCocone_nerve_iff_of_legs.{0, 1} H h₀ h₁ hl]
  exact existsUnique_desc p

/-- A pair of vectors, the first in `W`, as a tuple over the one point of the fold map. -/
def pairValue (W X : Vect) (w : W) (x : X) (i : Over (FinPtd.fold.{1} 2) 0) :
    ((pairWith W).obj X i.1 : Vect) :=
  (Fin.cases w (Fin.cases x finZeroElim) : ∀ j : Fin 2, ((pairWith W).obj X j : Vect)) i.1

/-- The point over the one point that is `0`. -/
abbrev fst₂ : Over (FinPtd.fold.{1} 2) 0 :=
  ⟨0, rfl⟩

/-- The point over the one point that is `1`. -/
abbrev snd₂ : Over (FinPtd.fold.{1} 2) 0 :=
  ⟨1, rfl⟩

/-- The tensor product over `ℚ` with a fixed space preserves colimits of every shape. -/
theorem preservesColimitsOfShape_tensorWith (K : SSet.{1}) (W : Vect) :
    PreservesColimitsOfShape K (nerveMap (tensorWith W)) := by
  classical
  refine preservesColimitsOfShape_nerveMap_of_legs.{0, 1} (tensorWith W)
    fun p a α hα hu b β hβ => ?_
  let M (X : Vect) (i : Over (FinPtd.fold.{1} 2) 0) : Type := ((pairWith W).obj X i.1 : Vect)
  have hpair : ∀ (X : Vect) (v : ∀ i, M X i),
      pairValue W X (v fst₂) (v snd₂) = v := fun X v => funext fun i => by
    obtain ⟨i, hi⟩ := i
    fin_cases i <;> rfl
  have hupd : ∀ (X : Vect) (w : W) (x : X),
      Function.update (pairValue W X w 0) snd₂ x = pairValue W X w x :=
    fun X w x => funext fun i => by
    obtain ⟨i, hi⟩ := i
    fin_cases i <;> simp [pairValue] <;> rfl
  let γ (w : W) (k : K _⦋0⦌) : nerveEquiv (p.app (op ⦋0⦌) k) ⟶ b :=
    ModuleCat.ofHom ((β k).hom ∘ₗ (tprod ℚ (s := M _)).toLinearMap (pairValue W _ w 0) snd₂)
  have hγ : ∀ w k x, (γ w k).hom x = (β k).hom (tprod ℚ (pairValue W _ w x)) :=
    fun w k x => congrArg (fun v => (β k).hom (tprod ℚ v)) (hupd _ w x)
  have hmap : ∀ {X Y : Vect} (g : X ⟶ Y) (v : ∀ i, M X i),
      ((tensorWith W).map g).hom (tprod ℚ v) =
        tprod ℚ (pairValue W Y (v fst₂) (g.hom (v snd₂))) := fun {X Y} g v => by
    refine (PiTensorProduct.map_tprod _ v).trans
      (congrArg (PiTensorProduct.tprod ℚ) (funext fun i => ?_))
    obtain ⟨i, hi⟩ := i
    fin_cases i <;> rfl
  have hw : ∀ w : W, ∃! f : a ⟶ b, ∀ k, α k ≫ f = γ w k := fun w => hu b (γ w) fun {k l} e =>
    ModuleCat.hom_ext (LinearMap.ext fun x => by
      rw [ModuleCat.hom_comp, LinearMap.comp_apply, hγ, hγ]
      exact ((congrArg (β l).hom (hmap (nerve.homEquiv (e.map p))
        (pairValue W _ w x))).symm.trans (ConcreteCategory.congr_hom (hβ e) _)))
  choose f hf hf' using hw
  have hfst : ∀ (X : Vect) (w : W) (x : X),
      pairValue W X w x = Function.update (pairValue W X 0 x) fst₂ w :=
    fun X w x => funext fun i => by
      obtain ⟨i, hi⟩ := i
      fin_cases i <;> simp [pairValue] <;> rfl
  have hadd : ∀ w w', f (w + w') = f w + f w' := fun w w' => (hf' _ _ fun k => by
    rw [Preadditive.comp_add, hf, hf]
    refine ModuleCat.hom_ext (LinearMap.ext fun x => ?_)
    rw [ModuleCat.hom_add, LinearMap.add_apply, hγ, hγ, hγ]
    refine Eq.trans (map_add (β k).hom _ _).symm (congrArg (β k).hom ?_)
    rw [hfst _ w, hfst _ w', hfst _ (w + w')]
    exact (MultilinearMap.map_update_add (tprod ℚ (s := M _)) _ _ _ _).symm).symm
  have hsmul : ∀ (c : ℚ) (w : W), f (c • w) = c • f w := fun c w => (hf' _ _ fun k => by
    rw [Linear.comp_smul, hf]
    refine ModuleCat.hom_ext (LinearMap.ext fun x => ?_)
    rw [ModuleCat.hom_smul, LinearMap.smul_apply, hγ, hγ]
    refine Eq.trans (map_smul (β k).hom c _).symm (congrArg (β k).hom ?_)
    rw [hfst _ w, hfst _ (c • w)]
    exact (MultilinearMap.map_update_smul (tprod ℚ (s := M _)) _ _ _ _).symm).symm
  have hi : ∀ i : Over (FinPtd.fold.{1} 2) 0, i = fst₂ ∨ i = snd₂ := fun i => by
    obtain ⟨i, hi⟩ := i
    fin_cases i <;> simp
  have hne : fst₂ ≠ snd₂ := fun e => Nat.zero_ne_one (congrArg (fun i => (i.1 : ℕ)) e)
  let F : MultilinearMap ℚ (M a) b :=
    { toFun := fun v => (f (v fst₂)).hom (v snd₂)
      map_update_add' := fun v i x y => by
        obtain rfl | rfl := hi i
        · rw [Function.update_self, Function.update_self, Function.update_self,
            Function.update_of_ne hne.symm, Function.update_of_ne hne.symm,
            Function.update_of_ne hne.symm]
          exact congrArg (fun φ : a ⟶ b => φ.hom (v snd₂)) (hadd x y)
        · rw [Function.update_self, Function.update_self, Function.update_self,
            Function.update_of_ne hne, Function.update_of_ne hne, Function.update_of_ne hne]
          exact map_add (f (v fst₂)).hom x y
      map_update_smul' := fun v i c x => by
        obtain rfl | rfl := hi i
        · rw [Function.update_self, Function.update_self, Function.update_of_ne hne.symm,
            Function.update_of_ne hne.symm]
          exact congrArg (fun φ : a ⟶ b => φ.hom (v snd₂)) (hsmul c x)
        · rw [Function.update_self, Function.update_self, Function.update_of_ne hne,
            Function.update_of_ne hne]
          exact map_smul (f (v fst₂)).hom c x }
  refine ⟨ModuleCat.ofHom (lift F), fun k => ModuleCat.hom_ext (PiTensorProduct.ext
    (MultilinearMap.ext fun v => ?_)), fun g hg => ModuleCat.hom_ext (PiTensorProduct.ext
      (MultilinearMap.ext fun v => ?_))⟩
  · have h1 : lift F (((tensorWith W).map (α k)).hom (tprod ℚ v)) =
        F (pairValue W a (v fst₂) ((α k).hom (v snd₂))) :=
      (congrArg (lift F) (hmap (α k) v)).trans (lift.tprod _)
    refine h1.trans ((ConcreteCategory.congr_hom (hf (v fst₂) k) (v snd₂)).trans ?_)
    exact (hγ _ k _).trans (congrArg (fun t => (β k).hom (tprod ℚ t)) (hpair _ v))
  · refine Eq.trans ?_ (lift.tprod v).symm
    let g' (w : W) : a ⟶ b := ModuleCat.ofHom (g.hom ∘ₗ (tprod ℚ (s := M a)).toLinearMap
      (pairValue W a w 0) snd₂)
    have hg' : ∀ w y, (g' w).hom y = g.hom (tprod ℚ (pairValue W a w y)) :=
      fun w y => congrArg (fun t => g.hom (tprod ℚ t)) (hupd _ w y)
    have h2 : g' (v fst₂) = f (v fst₂) := hf' _ _ fun k => ModuleCat.hom_ext
      (LinearMap.ext fun x => by
        refine ((hg' _ _).trans ?_).trans (hγ _ k x).symm
        refine Eq.trans ?_ (ConcreteCategory.congr_hom (hg k) _)
        exact (congrArg g.hom (hmap (α k) (pairValue W _ (v fst₂) x))).symm)
    refine Eq.trans ?_ (ConcreteCategory.congr_hom h2 (v snd₂))
    exact (congrArg (fun t => g.hom (tprod ℚ t)) (hpair _ v)).symm.trans (hg' _ _).symm

end FoundationalLemmas.TensorPresentable.RatVect
