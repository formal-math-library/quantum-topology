import Canon.Lemmas.StatementNotions.EtaleCohomology.ExtBasisMaps
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Closing.CommonZeros
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Flag.ClassBases
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Site.OpenExtensions
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Site.OpenInclusion

/-!
# Bases of extensions modulo those of a quotient

Classes may be a basis of the extensions of an inverse image modulo those of a quotient. If the
quotient is the restriction to the complement of an open substack, then this means that the classes
are a basis on the open substack. In contrast to this substack, the quotient can be found after a
base change.

## Main definitions

* `StatementNotions.EtaleCohomology.IsBasisModulo`

## Main results

* `FurtherNotions.WebsterWilliamson.isBasisModulo_inverseImageClass_iff`: bases on open substacks.
* `FurtherNotions.WebsterWilliamson.isBasisModulo_inverseImageClass_of_square`: base change.
-/

universe w w' wa wb v v' va vb u u' ua ub

open CategoryTheory Limits Abelian

noncomputable section

namespace StatementNotions.EtaleCohomology

variable {A : Type u} [Category.{v} A] [Abelian A] [HasExt.{w} A] [EnoughInjectives A]
  {B : Type u'} [Category.{v'} B] [Abelian B] [HasExt.{w'} B] {U : A ⥤ B} [U.Additive]
  [PreservesFiniteLimits U] [PreservesFiniteColimits U] {ι : Type*} [Fintype ι] {M : ι → A} {N : B}
  {d : ι → ℕ} (x : ∀ i, Ext (U.obj (M i)) N (d i)) {P : A} {Y : B} (s : U.obj P ⟶ Y) (n : ℕ)

/-- The extensions by a quotient `Y` of `U P` are extensions by `U P`, and the classes `x` are a
basis of all extensions by `U P` modulo those by `Y`. -/
def IsBasisModulo : Prop :=
  Function.Bijective fun w : Ext Y N n × (∀ i : {i // d i ≤ n}, Ext P (M i) (n - d i)) ↦
    (Ext.mk₀ s).comp w.1 (zero_add n) + extSum U x P n w.2

variable {x s} {C : Type ub} [Category.{vb} C] [Abelian C] [HasExt.{wb} C] {W : B ⥤ C} [W.Additive]
  [PreservesFiniteLimits W] [PreservesFiniteColimits W] {N' : C} (f : W.obj N ≅ N')

section Composite

variable {V : A ⥤ C} [V.Additive] [PreservesFiniteLimits V] [PreservesFiniteColimits V]
  (α : V ≅ U ⋙ W) {x' : ∀ i, Ext (V.obj (M i)) N' (d i)}
  (hx : ∀ i, (Ext.mk₀ (α.hom.app (M i))).comp (((x i).mapExactFunctor W).comp (Ext.mk₀ f.hom)
    (add_zero _)) (zero_add _) = x' i) [Epi s]
  (hs : ∀ n (z : Ext (U.obj P) N n), z.mapExactFunctor W = 0 ↔
    ∃ w : Ext Y N n, (Ext.mk₀ s).comp w (zero_add n) = z)
  (hs' : ∀ n, Function.Injective ((Ext.mk₀ s).precomp N (zero_add (n + 1))) ↔
    Function.Surjective (W.mapExtAddHom (U.obj P) N n))

include hx hs hs'

/-- If an exact functor kills exactly the extensions by a quotient, then a basis modulo those is a
basis of their images. -/
theorem isBasisModulo_iff : (∀ n, IsBasisModulo x s n) ↔ ∀ n, IsExtBasis V x' P n := by
  let θ (n : ℕ) : Ext (W.obj (U.obj P)) (W.obj N) n → Ext (V.obj P) N' n := fun z ↦
    ((Ext.mk₀ (α.hom.app P)).comp z (zero_add n)).comp (Ext.mk₀ f.hom) (add_zero n)
  have hθ (n : ℕ) : Function.Bijective (θ n) := by
    refine (bijective_comp_mk₀ (V.obj P) n f.hom).comp (Function.bijective_iff_has_inverse.2
      ⟨(Ext.mk₀ (α.inv.app P)).precomp _ (zero_add n), fun z ↦ by simp, fun z ↦ by simp⟩)
  have key (n : ℕ) (w : Ext Y N n) (y : ∀ i : {i // d i ≤ n}, Ext P (M i) (n - d i)) :
      θ n (((Ext.mk₀ s).comp w (zero_add n) + extSum U x P n y).mapExactFunctor W) =
        extSum V x' P n y := by
    have h := restrictExt_extSum f α hx (𝟙 _) y
    rw [Ext.mk₀_id_comp, Category.id_comp] at h
    rw [Ext.mapExactFunctor_add, (hs n _).2 ⟨w, rfl⟩, zero_add]
    exact h
  simp only [isExtBasis_iff]
  constructor
  · refine fun h n ↦ ⟨(injective_iff_map_eq_zero _).2 fun y hy ↦ ?_, fun z ↦ ?_⟩
    · obtain ⟨w, hw⟩ := (hs n (extSum U x P n y)).1 <| (hθ n).1 <| by
        have := key n 0 y
        rw [Ext.comp_zero, zero_add, hy] at this
        simpa [θ] using this
      have : ((-w, y) : _ × _) = (0, 0) := (h n).1 (by simp [hw])
      exact congr(($this).2)
    · obtain ⟨z, rfl⟩ := (hθ n).2 z
      obtain ⟨z, rfl⟩ := (hs' n).1 (fun w w' hw ↦ congr(($((h (n + 1)).1
        (a₁ := (w, 0)) (a₂ := (w', 0)) congr($hw + _))).1)) z
      obtain ⟨⟨w, y⟩, rfl⟩ := (h n).2 z
      exact ⟨y, (key n w y).symm⟩
  · refine fun h n ↦ ⟨fun w w' hw ↦ ?_, fun z ↦ ?_⟩
    · have h₁ : w.2 = w'.2 := (h n).1 <| by
        rw [← key n w.1, ← key n w'.1]
        exact congr(θ n (($hw).mapExactFunctor W))
      refine Prod.ext ?_ h₁
      have h₂ : (Ext.mk₀ s).comp w.1 (zero_add n) = (Ext.mk₀ s).comp w'.1 (zero_add n) :=
        add_right_cancel (hw.trans congr(_ + extSum U x P n $h₁.symm))
      cases n with
      | zero => exact Ext.precomp_mk₀_injective_of_epi N s h₂
      | succ n =>
        refine (hs' n).2 (fun z ↦ ?_) h₂
        obtain ⟨y, hy⟩ := (h n).2 (θ n z)
        exact ⟨_, (hθ n).1 ((key n 0 y).trans hy)⟩
    · obtain ⟨y, hy⟩ := (h n).2 (θ n (z.mapExactFunctor W))
      have h₁ : (z - extSum U x P n y).mapExactFunctor W = 0 := by
        have h₂ := (hθ n).1 ((key n 0 y).trans hy)
        rw [Ext.comp_zero, zero_add] at h₂
        exact (map_sub (W.mapExtAddHom _ _ n) _ _).trans (sub_eq_zero.2 h₂.symm)
      obtain ⟨w, hw⟩ := (hs n _).1 h₁
      exact ⟨(w, y), eq_sub_iff_add_eq.1 hw⟩

end Composite

/-- Bases modulo extensions by a quotient in a square of exact functors. -/
theorem isBasisModulo_of_square {A' : Type ua} [Category.{va} A'] [Abelian A'] [HasExt.{wa} A']
    [EnoughInjectives A'] {G : A ⥤ A'} [G.Additive] [PreservesFiniteLimits G]
    [PreservesFiniteColimits G] {V : A' ⥤ C} [V.Additive] [PreservesFiniteLimits V]
    [PreservesFiniteColimits V] (α : G ⋙ V ≅ U ⋙ W)
    {M' : ι → A'} {x' : ∀ i, Ext (V.obj (M' i)) N' (d i)} (e : ∀ i, G.obj (M i) ≅ M' i)
    (hx : ∀ i, (Ext.mk₀ (α.hom.app (M i))).comp (((x i).mapExactFunctor W).comp (Ext.mk₀ f.hom)
      (add_zero _)) (zero_add _) = (Ext.mk₀ (V.map (e i).hom)).comp (x' i) (zero_add _))
    {P' : A'} {j : P' ⟶ G.obj P} (h₁ : ∀ i m, Function.Bijective (restrictExt G j (M i) m))
    (h₂ : Function.Bijective (restrictExt W (V.map j ≫ α.hom.app P) N n)) {Y' : C}
    {s' : V.obj P' ⟶ Y'} {j' : Y' ⟶ W.obj Y} (hj : s' ≫ j' = (V.map j ≫ α.hom.app P) ≫ W.map s)
    (h₃ : Function.Bijective (restrictExt W j' N n)) (h : IsBasisModulo x' s' n) :
    IsBasisModulo x s n := by
  have := comp_preservesFiniteLimits G V
  have := comp_preservesFiniteColimits G V
  have hr := Function.Bijective.piMap fun i : {i // d i ≤ n} ↦
    (bijective_comp_mk₀ P' (n - d i) (e i).hom).comp (h₁ i (n - d i))
  have hq := (bijective_comp_mk₀ Y' n f.hom).comp h₃
  refine (Function.Bijective.of_comp_iff' ((bijective_comp_mk₀ _ n f.hom).comp h₂) _).1 ?_
  refine (congrArg Function.Bijective (funext fun ⟨w, y⟩ ↦ ?_)).mpr (h.comp (hq.prodMap hr))
  refine ((congrArg (fun z ↦ z.comp (Ext.mk₀ f.hom) (add_zero n)) (map_add (restrictExt W
    (V.map j ≫ α.hom.app P) N n) _ _)).trans (Ext.add_comp ..)).trans (congrArg₂ (· + ·) ?_ ?_)
  · rw [restrictExt_apply, Ext.mapExactFunctor_comp, Ext.mapExactFunctor_mk₀,
      Ext.mk₀_comp_mk₀_assoc, ← hj, ← Ext.mk₀_comp_mk₀_assoc, Ext.comp_assoc_of_third_deg_zero]
    rfl
  refine (restrictExt_extSum f α hx (V.map j) y).trans ?_
  rw [extSum_apply, extSum_apply, Ext.comp_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  change _ = (((restrictExt G j (M i) (n - d i) (y i)).comp (Ext.mk₀ (e i).hom)
    (add_zero _)).mapExactFunctor V).comp (x' i) (Nat.sub_add_cancel i.2)
  rw [restrictExt_apply, Ext.mapExactFunctor_comp, Ext.mapExactFunctor_comp,
    Ext.mapExactFunctor_mk₀, Ext.mapExactFunctor_mk₀, ← mapExactFunctor_functor_comp,
    Ext.comp_assoc_of_third_deg_zero,
    Ext.comp_assoc _ _ _ _ (Nat.sub_add_cancel i.2) (by have := i.2; lia),
    Ext.comp_assoc_of_second_deg_zero]

end StatementNotions.EtaleCohomology

namespace FurtherNotions.WebsterWilliamson

open _root_.WebsterWilliamson QuotientStack Chart Charts StatementNotions.EtaleCohomology

variable {k : Type} [Field k] [Fintype k] {F : Type} [Field F] [Algebra k F]
  [Algebra.IsAlgebraic k F] {ℓ : ℕ} [Fact ℓ.Prime] [NeZero (ℓ : k)]
  [∀ S : QuotientStack k, HasExt.{w} (Sheaf (etaleTopology S F) (ModuleCat.{0} ℤ_[ℓ]))]
  {κ : Type*} [Fintype κ] {β : κ → ℤ} {b : ℤ} {d : κ → ℕ} {n : ℕ}

section Open

variable {S T : QuotientStack k} {π : Map T S} (hπ : π.IsSmooth) {U : OpenPart T}
  {X : Sheaf (etaleTopology S F) (ModuleCat.{0} ℤ_[ℓ])}
  {Y : Sheaf (etaleTopology T F) (ModuleCat.{0} ℤ_[ℓ])} {s : (inverseImage hπ ℤ_[ℓ]).obj X ⟶ Y}
  (hs : IsOpenQuotient (openSubstack_of_hom F U) s)
  {z : ∀ i, Ext (C := Sheaf (etaleTopology T F) (ModuleCat.{0} ℤ_[ℓ])) (constantSheaf F ℓ ∅ (β i))
    (constantSheaf F ℓ ∅ b) (d i)}
  {z' : ∀ i, Ext (C := Sheaf (etaleTopology (Weil.openSubstack U) F) (ModuleCat.{0} ℤ_[ℓ]))
    (constantSheaf F ℓ ∅ (β i)) (constantSheaf F ℓ ∅ b) (d i)}
  (hz : ∀ i, twistMap U.isSmooth_inclusion (β i) b (d i) (z i) = z' i)

include hs hz

/-- Classes are a basis modulo those on the complement of an open substack if and only if they are a
basis on the open substack. -/
theorem isBasisModulo_inverseImageClass_iff :
    (∀ n, IsBasisModulo (fun i ↦ inverseImageClass hπ (z i)) s n) ↔ ∀ n,
      IsExtBasis (inverseImage (hπ.comp U.isSmooth_inclusion) ℤ_[ℓ])
        (fun i ↦ inverseImageClass (hπ.comp U.isSmooth_inclusion) (z' i)) X n := by
  have := hs.epi
  have hb (A : Type) [CommRing A] [Algebra k A] : Function.Bijective (U.inclusion.onGroup A) :=
    Function.bijective_id
  have hU (A : Type) [CommRing A] [Algebra k A] :
      Function.Injective (U.inclusion.onPoints (A := A)) := Subtype.val_injective
  have hs' : IsOpenQuotient (imagePart_of_hom (F := F) (φ := U.inclusion)) s :=
    hs.congr fun q ↦ by
      rw [imagePart_iff_of_bijective hb]
      exact ⟨fun h ↦ ⟨⟨_, h⟩, rfl⟩, fun ⟨x, hx⟩ ↦ show q.point ∈ U.1 q.ring from hx ▸ x.2⟩
  refine isBasisModulo_iff (constantIso F U.isSmooth_inclusion ℓ b)
    (inverseImageCompNatIso F ℓ U.isSmooth_inclusion hπ).symm (fun i ↦ ?_)
      (fun n x ↦ mapExactFunctor_eq_zero_iff_of_isOpenQuotient U.isSmooth_inclusion hs' @hb @hU x)
      (fun n ↦ injective_precomp_iff_of_isOpenQuotient U.isSmooth_inclusion hs' @hb @hU)
  rw [← hz]
  exact mk₀_comp_extMap (constantIso F U.isSmooth_inclusion ℓ b) ℤ_[ℓ] (z i) _ _
    (inverseImageCompNatIso_inv_comp_constantIso U.isSmooth_inclusion hπ (β i))

end Open

section Square

variable {S₀ S T₀ T : QuotientStack k} {φ : Map S₀ S} (hφ : φ.IsSmooth) {π₀ : Map T₀ S₀}
  (hπ₀ : π₀.IsSmooth) {π : Map T S} (hπ : π.IsSmooth) {a : Map T₀ T} (ha : a.IsSmooth)
  (t : (π.comp a).Translation (φ.comp π₀))
  {z : ∀ i, Ext (C := Sheaf (etaleTopology T F) (ModuleCat.{0} ℤ_[ℓ])) (constantSheaf F ℓ ∅ (β i))
    (constantSheaf F ℓ ∅ b) (d i)}
  {z₀ : ∀ i, Ext (C := Sheaf (etaleTopology T₀ F) (ModuleCat.{0} ℤ_[ℓ]))
    (constantSheaf F ℓ ∅ (β i)) (constantSheaf F ℓ ∅ b) (d i)}
  {X : Sheaf (etaleTopology S F) (ModuleCat.{0} ℤ_[ℓ])}
  {X₀ : Sheaf (etaleTopology S₀ F) (ModuleCat.{0} ℤ_[ℓ])} {j : X₀ ⟶ (inverseImage hφ ℤ_[ℓ]).obj X}
  {Y : Sheaf (etaleTopology T F) (ModuleCat.{0} ℤ_[ℓ])} {s : (inverseImage hπ ℤ_[ℓ]).obj X ⟶ Y}
  {Y₀ : Sheaf (etaleTopology T₀ F) (ModuleCat.{0} ℤ_[ℓ])}
  {s₀ : (inverseImage hπ₀ ℤ_[ℓ]).obj X₀ ⟶ Y₀} {j' : Y₀ ⟶ (inverseImage ha ℤ_[ℓ]).obj Y}

/-- In a square of quotient stacks that do not change classes, those on one side are a basis modulo
those of a quotient if those on the other side are. -/
theorem isBasisModulo_inverseImageClass_of_square
    (hz : ∀ i, twistMap ha (β i) b (d i) (z i) = z₀ i)
    (h₁ : ∀ b n, Function.Bijective (restrictExt (inverseImage hφ ℤ_[ℓ]) j
      (constantSheaf F ℓ ∅ b) n))
    (h₂ : Function.Bijective (restrictExt (inverseImage ha ℤ_[ℓ]) ((inverseImage hπ₀ ℤ_[ℓ]).map j ≫
      (squareIso F ℓ hφ hπ₀ hπ ha t).hom.app X) (constantSheaf F ℓ ∅ b) n))
    (hj : s₀ ≫ j' = ((inverseImage hπ₀ ℤ_[ℓ]).map j ≫
      (squareIso F ℓ hφ hπ₀ hπ ha t).hom.app X) ≫ (inverseImage ha ℤ_[ℓ]).map s)
    (h₃ : Function.Bijective (restrictExt (inverseImage ha ℤ_[ℓ]) j' (constantSheaf F ℓ ∅ b) n))
    (h₄ : IsBasisModulo (fun i ↦ inverseImageClass hπ₀ (z₀ i)) s₀ n) :
    IsBasisModulo (fun i ↦ inverseImageClass hπ (z i)) s n := by
  refine isBasisModulo_of_square n (constantIso F ha ℓ b) (squareIso F ℓ hφ hπ₀ hπ ha t)
    (fun i ↦ constantIso F hφ ℓ (β i)) (fun i ↦ ?_) (fun i ↦ h₁ _) h₂ hj h₃ h₄
  rw [← hz]
  refine (mk₀_comp_extMap (constantIso F ha ℓ b) ℤ_[ℓ] (z i) _ _
    (squareIso_comp_constantIso hφ hπ₀ hπ ha t (β i))).trans ?_
  exact (Ext.mk₀_comp_mk₀_assoc _ _ _).symm

end Square

end FurtherNotions.WebsterWilliamson
