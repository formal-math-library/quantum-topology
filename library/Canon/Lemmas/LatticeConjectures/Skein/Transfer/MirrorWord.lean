import Canon.Lemmas.LatticeConjectures.Skein.Transfer.MirrorPairs
import Canon.Lemmas.LatticeConjectures.Skein.Transfer.PointPairs
import Canon.Lemmas.LatticeConjectures.WalkerWang.General.NetSlots

/-!
# The word of a bent mirrored vertex is cups of chords

The family of a fusion vertex sees the adjoint of the cups of its vertex from the root, through
the adjoint caps of the bundle of the root edge. Bent up by nested pairs of the five other sides,
this is the cups of the chords of the vertex on the mirrors of those sides followed by the bundle.
The proof does not ask the word of the vertex and its mirror to be disjoint, so it also holds at
a vertex with a loop.

## Main results

* `LatticeConjectures.Modular.IsCups.transpose_rootPart`: the bend in the category of a theory.
* `LatticeConjectures.Modular.IsCups.exists_map_rootWord`: its image under a monoidal functor.
* `LatticeConjectures.Skein.Splittings.Vacuum.exists_isCups_mirrorRowWord`: the word of a bent
  mirrored vertex of selected curves.
-/

universe w v u t

open CategoryTheory MonoidalCategory Limits Functor.LaxMonoidal Functor.OplaxMonoidal FusionTheory
  CombinatorialMapB

noncomputable section

namespace LatticeConjectures.Modular

section Functor

variable {α : Type t} {A : Type*} [Category A] [MonoidalCategory A] {C : Type u} [Category.{v} C]
  [MonoidalCategory C] (F : A ⥤ C) [F.Monoidal] {obj : α → A} {obj' : α → C}
  (e : ∀ a, F.obj (obj a) ≅ obj' a)

/-- Reading the parts of a word backwards, step by step. -/
theorem map_fiveIso_step (l m : List α) {X : A} {Y : C} (s : X ⟶ wordObj obj m)
    (s' : wordObj obj' m ⟶ Y) (tail : Y ⟶ F.obj X)
    (h : s' ≫ tail ≫ F.map s = (mapWordIso F e m).inv) :
    ((appendIso obj' l m).hom ≫ ((mapWordIso F e l).inv ⊗ₘ s')) ≫
        (F.obj (wordObj obj l) ◁ tail ≫ μ F (wordObj obj l) X) ≫
          F.map (wordObj obj l ◁ s ≫ (appendIso obj l m).inv) =
      (mapWordIso F e (l ++ m)).inv := by
  rw [← cancel_mono (mapWordIso F e (l ++ m)).hom, Iso.inv_hom_id]
  simp only [F.map_comp, Category.assoc]
  rw [← μ_natural_right_assoc, mapWordIso_append, Functor.Monoidal.μ_δ_assoc,
    ← id_tensorHom, ← id_tensorHom, tensorHom_comp_tensorHom_assoc,
    tensorHom_comp_tensorHom_assoc, tensorHom_comp_tensorHom_assoc]
  simp only [Category.assoc, Category.comp_id, Iso.inv_hom_id]
  rw [reassoc_of% h, Iso.inv_hom_id, id_tensorHom_id, Category.id_comp, Iso.hom_inv_id]

/-- A word of five parts read backwards in one tensor image. -/
theorem map_fiveIso_inv (a b c d f : List α) :
    ((fiveIso obj' a b c d f).hom ≫ ((mapWordIso F e a).inv ⊗ₘ ((mapWordIso F e b).inv ⊗ₘ
        ((mapWordIso F e c).inv ⊗ₘ ((mapWordIso F e d).inv ⊗ₘ (mapWordIso F e f).inv))))) ≫
      (F.obj (wordObj obj a) ◁ (F.obj (wordObj obj b) ◁ (F.obj (wordObj obj c) ◁
        μ F (wordObj obj d) (wordObj obj f) ≫ μ F _ _) ≫ μ F _ _) ≫ μ F _ _) ≫
        F.map (fiveIso obj a b c d f).inv =
      (mapWordIso F e (a ++ (b ++ (c ++ (d ++ f))))).inv := by
  have h₁ : ((appendIso obj' d f).hom ≫
      ((mapWordIso F e d).inv ⊗ₘ (mapWordIso F e f).inv)) ≫ μ F _ _ ≫
        F.map (appendIso obj d f).inv = (mapWordIso F e (d ++ f)).inv := by
    have h := map_fiveIso_step F e d f (X := wordObj obj f) (𝟙 _) (mapWordIso F e f).inv (𝟙 _)
      (by simp)
    simpa using h
  have h₂ := map_fiveIso_step F e a _ _ _ _
    (map_fiveIso_step F e b _ _ _ _ (map_fiveIso_step F e c _ _ _ _ h₁))
  refine Eq.trans (congrArg₂ (· ≫ ·) ?_ (congrArg (_ ≫ ·) (congrArg F.map ?_))) h₂
  · simp [fiveIso, ← id_tensorHom]
  · simp [fiveIso]

end Functor

variable {M : Type w} [Fintype M] [DecidableEq M] {T : FusionTheory M} {α : Type t}
  {pt : α → M × Bool}

section Caps

variable {σ : α → α} (hσ : ∀ a, pt (σ a) = opposite (pt a))

/-- The adjoint of nested caps is nested cups. -/
theorem adjointHom_nestedCap : ∀ w acc : List α,
    adjointHom (nestedCap hσ w acc) =
      nestedInsert (obj := fun a => pointObj T (pt a)) (cupAt hσ) w acc
  | [], acc => adjointHom_leftUnitor _
  | a :: w, acc => by
    have h : ∀ {X Y W H K : T.Obj} (c : X ⊗ Y ⟶ 𝟙_ T.Obj) (N : W ⊗ H ⟶ Y ⊗ K),
        adjointHom ((α_ X W H).hom ≫ X ◁ N ≫ (α_ X Y K).inv ≫ c ▷ K ≫ (λ_ K).hom) =
          (λ_ K).inv ≫ adjointHom c ▷ K ≫ (α_ X Y K).hom ≫ X ◁ adjointHom N ≫
            (α_ X W H).inv := fun c N => by
      simp [adjointHom_comp, adjointHom_whiskerLeft, adjointHom_whiskerRight,
        adjointHom_leftUnitor, adjointHom_associator_hom, adjointHom_associator_inv]
    refine (h (capAt hσ a) (nestedCap hσ w (σ a :: acc))).trans ?_
    rw [capAt, adjointHom_adjointHom, adjointHom_nestedCap w (σ a :: acc)]
    rfl

/-- On a bundle that repeats no point with its partners, the adjoint of its nested caps is the
nested pairs of the partners. -/
theorem adjointHom_nestedCap_eq_nestedPairs (hσ' : Function.Involutive σ) {w : List α}
    (e : mirrorWord σ ((w.map σ).reverseAux []) = w) (hw : (w ++ (w.map σ).reverseAux []).Nodup) :
    adjointHom (nestedCap (T := T) hσ w []) =
      nestedPairs hσ' (cupAt hσ) ((w.map σ).reverseAux []) ≫
        eqToHom (congrArg (pointsObj T pt) e) ▷ _ := by
  rw [adjointHom_nestedCap]
  exact eq_nestedPairs_of_isCups hσ' _ e hw (isCups_nestedInsert _ w)

end Caps

section Root

variable {j τ : α → α} (hj : ∀ a, pt (j a) = opposite (pt a))
  (hτ : ∀ a, pt (τ a) = opposite (pt a))

/-- The adjoint of cups seen from the first part of their word, through a cup on that part. -/
def rootPart {R Z q : List α} (cR : 𝟙_ T.Obj ⟶ pointsObj T pt Z ⊗ pointsObj T pt R)
    (f : 𝟙_ T.Obj ⟶ pointsObj T pt (R ++ q)) : pointsObj T pt q ⟶ pointsObj T pt Z :=
  (λ_ _).inv ≫ cR ▷ _ ≫ (α_ _ _ _).hom ≫ pointsObj T pt Z ◁
    ((appendIso (fun a => pointObj T (pt a)) R q).inv ≫ adjointHom f) ≫ (ρ_ _).hom

variable (hj' : Function.Involutive j) (hτ' : Function.Involutive τ) {R Z q : List α}
  (hZ : mirrorWord j R = Z) {cR : 𝟙_ T.Obj ⟶ pointsObj T pt Z ⊗ pointsObj T pt R}
  (hc : cR = nestedPairs hj' (cupAt hj) R ≫ eqToHom (congrArg (pointsObj T pt) hZ) ▷ _)
  {f : 𝟙_ T.Obj ⟶ pointsObj T pt (R ++ q)}
  (hf : IsCups (obj := fun a => pointObj T (pt a)) τ (cupAt hτ) (R ++ q) f)

include hτ' hc hf in
/-- **The bend.** Cups seen from the first part of their word and bent round by the nested pairs
of the rest are the cups of the matching seen from across. -/
theorem IsCups.transpose_rootPart :
    IsCups (obj := fun a => pointObj T (pt a)) (fun a => j (τ (j a)))
      (cupAt (pt_transpose hj hτ)) (mirrorWord j q ++ Z)
      (nestedPairs hj' (cupAt hj) q ≫ pointsObj T pt (mirrorWord j q) ◁ rootPart cR f ≫
        (appendIso (fun a => pointObj T (pt a)) (mirrorWord j q) Z).inv) := by
  subst hZ hc
  have h := (hf.transpose_nestedPairs hj hτ hj' hτ').cast (mirrorWord_append j R q)
  set obj := fun a => pointObj T (pt a)
  have key : ∀ (W : List α) (e : mirrorWord j q ++ mirrorWord j R = W),
      ((Skein.nestCups (nestedPairs hj' (cupAt hj) q) (nestedPairs hj' (cupAt hj) R) ≫
          (((appendIso obj _ _).inv ≫ eqToHom (congrArg (wordObj obj) e)) ⊗ₘ
            (appendIso obj R q).inv)) ≫ wordObj obj W ◁ adjointHom f ≫ (ρ_ _).hom) ≫
          eqToHom (congrArg (wordObj obj) e.symm) =
        nestedPairs hj' (cupAt hj) q ≫ wordObj obj (mirrorWord j q) ◁
          rootPart (Z := mirrorWord j R) (nestedPairs hj' (cupAt hj) R) f ≫
            (appendIso obj _ _).inv := by
    rintro _ rfl
    rw [eqToHom_refl, Category.comp_id, Category.comp_id, Category.assoc,
      Skein.nestCups_comp_cap, rootPart]
  rw [nestedPairs_append, key _ (mirrorWord_append j R q).symm] at h
  simpa using h

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] (F : T.Obj ⥤ C) [F.Monoidal]
  {obj' : α → C} (e : ∀ a, F.obj (pointObj T (pt a)) ≅ obj' a)
  {cup' : ∀ a, 𝟙_ C ⟶ obj' a ⊗ obj' (j a)}
  {cup'' : ∀ a, 𝟙_ C ⟶ obj' a ⊗ obj' (j (τ (j a)))}
  (hcup' : ∀ a, ε F ≫ F.map (cupAt hj a) ≫ δ F (pointObj T (pt a)) (pointObj T (pt (j a))) ≫
    ((e a).hom ⊗ₘ (e (j a)).hom) = cup' a)
  (hcup'' : ∀ a, ε F ≫ F.map (cupAt (pt_transpose hj hτ) a) ≫
    δ F (pointObj T (pt a)) (pointObj T (pt (j (τ (j a))))) ≫
      ((e a).hom ⊗ₘ (e (j (τ (j a)))).hom) = cup'' a)

include hτ' hc hf hcup' hcup'' in
/-- The image of the bend, read point by point. -/
theorem IsCups.map_transpose_rootPart :
    IsCups (fun a => j (τ (j a))) cup'' (mirrorWord j q ++ Z)
      (nestedPairs hj' cup' q ≫ _ ◁ ((mapWordIso F e q).inv ≫ F.map (rootPart cR f) ≫
        (mapWordIso F e Z).hom) ≫ (appendIso obj' (mirrorWord j q) Z).inv) := by
  have h := (IsCups.transpose_rootPart hj hτ hj' hτ' hZ hc hf).map_functor F e hcup''
  rw [← map_nestedPairs hj' (cupAt hj) F e hcup']
  rw [F.map_comp, F.map_comp, Category.assoc, Category.assoc, mapWordIso_append,
    ← δ_natural_right_assoc] at h
  simp only [Category.assoc, ← id_tensorHom, tensorHom_comp_tensorHom_assoc, Category.comp_id,
    Category.id_comp, Iso.hom_inv_id_assoc] at h ⊢
  exact h

include hτ' hc hcup' hcup'' in
/-- **The image of the word of a bent mirrored vertex in one sheet**: with nested pairs on the
five sides it is cups of the matching seen from across, split at the mirrored sides and the
root. -/
theorem IsCups.exists_map_rootWord {a b c d k : List α}
    {f : 𝟙_ T.Obj ⟶ pointsObj T pt (R ++ (a ++ (b ++ (c ++ (d ++ k)))))}
    (hf : IsCups (obj := fun a => pointObj T (pt a)) τ (cupAt hτ) _ f)
    {Wa Wb Wc Wd Wk : List α} (hWa : mirrorWord j a = Wa) (hWb : mirrorWord j b = Wb)
    (hWc : mirrorWord j c = Wc) (hWd : mirrorWord j d = Wd) (hWk : mirrorWord j k = Wk)
    {ca : 𝟙_ C ⟶ wordObj obj' Wa ⊗ wordObj obj' a} {cb : 𝟙_ C ⟶ wordObj obj' Wb ⊗ wordObj obj' b}
    {cc : 𝟙_ C ⟶ wordObj obj' Wc ⊗ wordObj obj' c} {cd : 𝟙_ C ⟶ wordObj obj' Wd ⊗ wordObj obj' d}
    {ck : 𝟙_ C ⟶ wordObj obj' Wk ⊗ wordObj obj' k}
    (ha : ca = nestedPairs hj' cup' a ≫ eqToHom (congrArg (wordObj obj') hWa) ▷ _)
    (hb : cb = nestedPairs hj' cup' b ≫ eqToHom (congrArg (wordObj obj') hWb) ▷ _)
    (hcc : cc = nestedPairs hj' cup' c ≫ eqToHom (congrArg (wordObj obj') hWc) ▷ _)
    (hd : cd = nestedPairs hj' cup' d ≫ eqToHom (congrArg (wordObj obj') hWd) ▷ _)
    (hk : ck = nestedPairs hj' cup' k ≫ eqToHom (congrArg (wordObj obj') hWk) ▷ _) :
    ∃ g : 𝟙_ C ⟶ wordObj obj' ((Wk ++ (Wd ++ (Wc ++ (Wb ++ Wa)))) ++ Z),
      IsCups (fun a => j (τ (j a))) cup'' _ g ∧
        ((Skein.nestCups (Skein.nestCups (Skein.nestCups (Skein.nestCups
              (ck ≫ _ ◁ (mapWordIso F e k).inv) (cd ≫ _ ◁ (mapWordIso F e d).inv))
              (cc ≫ _ ◁ (mapWordIso F e c).inv)) (cb ≫ _ ◁ (mapWordIso F e b).inv))
              (ca ≫ _ ◁ (mapWordIso F e a).inv) ≫
          _ ◁ ((F.obj (pointsObj T pt a) ◁ (F.obj (pointsObj T pt b) ◁
              (F.obj (pointsObj T pt c) ◁ μ F (pointsObj T pt d) (pointsObj T pt k) ≫
                μ F _ _) ≫ μ F _ _) ≫ μ F _ _) ≫
            F.map ((λ_ _).inv ≫ cR ▷ _ ≫ (α_ _ _ _).hom ≫ pointsObj T pt Z ◁
              adjointHom (f ≫ sixSplit (fun a => pointObj T (pt a)) R a b c d k) ≫
                (ρ_ _).hom))) ≫
          ((α_ _ _ _).hom ≫ (α_ _ _ _).hom ≫ (α_ _ _ _).hom) ▷ _) ≫
            _ ◁ (mapWordIso F e Z).hom =
        g ≫ (appendIso obj' _ Z).hom ≫ (fiveIso obj' _ _ _ _ _).hom ▷ _ := by
  subst hWa hWb hWc hWd hWk ha hb hcc hd hk
  have hW : mirrorWord j (a ++ (b ++ (c ++ (d ++ k)))) = mirrorWord j k ++ (mirrorWord j d ++
      (mirrorWord j c ++ (mirrorWord j b ++ mirrorWord j a))) := by simp [mirrorWord_eq]
  refine ⟨_, (IsCups.map_transpose_rootPart hj hτ hj' hτ' hZ hc hf F e hcup' hcup'').cast
    (congrArg (· ++ Z) hW), ?_⟩
  set obj := fun a => pointObj T (pt a)
  have hadj : adjointHom (f ≫ sixSplit obj R a b c d k) =
      pointsObj T pt R ◁ (fiveIso obj a b c d k).inv ≫
        (appendIso obj R (a ++ (b ++ (c ++ (d ++ k))))).inv ≫ adjointHom f := by
    have hs : sixSplit obj R a b c d k = (appendIso obj R (a ++ (b ++ (c ++ (d ++ k))))).hom ≫
        wordObj obj R ◁ (fiveIso obj a b c d k).hom := rfl
    have hi : ∀ l m : List α, adjointHom (appendIso obj l m).hom = (appendIso obj l m).inv :=
      fun l m => by rw [← adjointHom_appendIso_inv, adjointHom_adjointHom]
    have h5 : adjointHom (fiveIso obj a b c d k).hom = (fiveIso obj a b c d k).inv := by
      simp [fiveIso, adjointHom_comp, adjointHom_whiskerLeft, hi]
    rw [hs, adjointHom_comp, adjointHom_comp,
      adjointHom_whiskerLeft, h5, hi, Category.assoc]
  have hroot : (λ_ _).inv ≫ cR ▷ _ ≫ (α_ _ _ _).hom ≫ pointsObj T pt Z ◁
      (pointsObj T pt R ◁ (fiveIso obj a b c d k).inv ≫
        (appendIso obj R (a ++ (b ++ (c ++ (d ++ k))))).inv ≫ adjointHom f) ≫
        (ρ_ _).hom = (fiveIso obj a b c d k).inv ≫ rootPart cR f := by
    rw [rootPart, whiskerLeft_comp, Category.assoc, ← associator_naturality_right_assoc,
      ← whisker_exchange_assoc, ← leftUnitor_inv_naturality_assoc]
  rw [hadj, hroot]
  simp only [Category.assoc, eqToHom_refl, id_whiskerRight, Category.id_comp]
  rw [whisker_exchange_assoc, reassoc_of% nestCups_nestedPairs_five hj' cup' a b c d k,
    F.map_comp, ← whiskerLeft_comp, ← id_tensorHom, tensorHom_comp_tensorHom, Category.comp_id]
  simp only [Category.assoc]
  rw [reassoc_of% map_fiveIso_inv F e a b c d k]
  have hcast : ∀ (W : List α) (h : mirrorWord j (a ++ (b ++ (c ++ (d ++ k)))) = W) {V : C}
      (v : wordObj obj' W ⟶ V),
      eqToHom (congrArg (fun l => wordObj obj' (l ++ Z)) h) ≫ (appendIso obj' W Z).hom ≫
          v ▷ wordObj obj' Z =
        (appendIso obj' (mirrorWord j (a ++ (b ++ (c ++ (d ++ k))))) Z).hom ≫
          (eqToHom (congrArg (wordObj obj') h) ≫ v) ▷ wordObj obj' Z := by
    rintro _ rfl V v
    simp
  rw [hcast _ hW, Iso.inv_hom_id_assoc, tensorHom_def']

end Root

end LatticeConjectures.Modular

namespace LatticeConjectures.Skein

open Modular

section Partners

variable {M : Type w} {α : Type t} {C : Type u} [Category.{v} C] [MonoidalCategory C]
  [BraidedCategory C] [RightRigidCategory C] {θ : 𝟭 C ≅ 𝟭 C} {S : M → C} {pt : α → M × Bool}
  {σ : α → α} (hσ : ∀ a, pt (σ a) = opposite (pt a)) (hσ' : Function.Involutive σ)

include hσ' in
/-- The partner cups of a word without repetitions are its nested pairs. -/
theorem partnerCup_eq_nestedPairs {w : List α} (hw : w.Nodup) (hd : ∀ x ∈ w, σ x ∉ w) :
    partnerCup θ S hσ hσ' w = nestedPairs hσ' (pointCupAt θ S hσ) w ≫
      eqToHom (congrArg (wordObj fun a => pointColour S (pt a)) (mirrorWord_eq σ w)) ▷ _ := by
  have h : ∀ (W l : List α) (e : (W.map σ).reverseAux [] = l),
      IsCups σ (pointCupAt θ S hσ) (W ++ l) ((nestedInsert (pointCupAt θ S hσ) W [] ≫
        _ ◁ eqToHom (congrArg (wordObj fun a => pointColour S (pt a)) e)) ≫
          (appendIso (fun a => pointColour S (pt a)) W l).inv) := by
    rintro W _ rfl
    simpa using isCups_nestedInsert (pointCupAt θ S hσ) W
  exact eq_nestedPairs_of_isCups hσ' _ (mirrorWord_eq σ w)
    (nodup_mirror_append hσ'.injective hw hd)
    (h _ _ (wordObj_partner_partner hσ' w).symm)

end Partners

namespace Splittings.Vacuum

variable {M : Type w} [Fintype M] [DecidableEq M] {T : FusionTheory M}
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] [BraidedCategory C] [RightRigidCategory C]
  [HasFiniteBiproducts C] {B : T.Braiding} {θ : 𝟭 C ≅ 𝟭 C} {S : M → C} {σ : Splittings B θ S}
  (ν : Vacuum σ) (e : ∀ p, (realFunctor T S).obj (pointObj T p) ≅ pointColour S p)
  {D : Type w} {V E F P : Type*} [Fintype D] [DecidableEq D]
  {Γ : CombinatorialMapB D V E F} (L : PlaquetteCurves Γ P) (act : P → Bool) (dir : E → D)
  (lab : P → M)

omit [Fintype M] [DecidableEq M] in
/-- A bundle has no point and its partner on the other side of the edge. -/
theorem joinPoint_notMem_bundleWord {x : Γ.SidePoint L.mid L.corner} {e : E} {top : Bool}
    (hx : x ∈ bundleWord L act dir e top) : joinPoint x ∉ bundleWord L act dir e top := fun h => by
  obtain ⟨h₁, h₂, -⟩ := mem_sideWord.1 (List.mem_of_mem_filter hx)
  obtain ⟨h₁', -, -⟩ := mem_sideWord.1 (List.mem_of_mem_filter h)
  obtain ⟨d, c, t, n⟩ := x
  cases h₂
  exact Γ.flip_ne d (h₁'.trans h₁.symm)

omit [Fintype M] [DecidableEq M] in
/-- A corner in one sheet has no point and its partner in the other sheet. -/
theorem joinPoint_notMem_cornerSheet {x : Γ.SidePoint L.mid L.corner} {r : D} {out : Bool}
    {i : Fin 3} {top : Bool} (hx : x ∈ cornerSheet L act r out i top) :
    joinPoint x ∉ cornerSheet L act r out i top := fun h => by
  have hs : ∀ {y : Γ.SidePoint L.mid L.corner}, y ∈ cornerSheet L act r out i top →
      y.2.1 = true ∧ y.2.2.1 = (bif top then !out else out) := fun {y} hy => by
    cases top
    · exact (mem_sideWord.1 (List.mem_of_mem_filter hy)).2
    · obtain ⟨z, hz, rfl⟩ := List.mem_map.1 hy
      obtain ⟨-, h₂, h₃⟩ := mem_sideWord.1 (List.mem_of_mem_filter hz)
      obtain ⟨d, c, t, n⟩ := z
      cases h₂
      exact ⟨rfl, congrArg Bool.not h₃⟩
  obtain ⟨h₂, h₃⟩ := hs hx
  obtain ⟨-, h₃'⟩ := hs h
  obtain ⟨d, c, t, n⟩ := x
  cases h₂
  exact Bool.not_ne_self t (h₃'.trans h₃.symm)

/-- **The word of a bent mirrored vertex of selected curves.** At a fusion root it consists, sheet
by sheet, of cups of the chords on the partners of the five sides beside the root and the bundle
of the root edge. -/
theorem exists_isCups_mirrorRowWord
    (hcup : letI := ν.realMonoidal
      ∀ p, ε (realFunctor T S) ≫ (realFunctor T S).map (Modular.cup p) ≫
          δ (realFunctor T S) (pointObj T p) (pointObj T (opposite p)) ≫
            ((e p).hom ⊗ₘ (e (opposite p)).hom) = pointCup θ S p)
    (hdir : Γ.IsBranching dir) {r : D} (hr : Γ.IsRoot dir r) (ho : dir (Γ.edge r) = r) :
    let obj := fun x => pointColour S (pointLabel L lab x)
    let Z := bundleWord L act dir (Γ.edge r)
    let W := fun top =>
      partnerPair joinPoint (cornerSheet L act r true 2) top ++
        (partnerPair joinPoint (bundleWord L act dir (Γ.edge (Γ.secondLeg dir r))) top ++
          (partnerPair joinPoint (cornerSheet L act r true 1) top ++
            (partnerPair joinPoint (bundleWord L act dir (Γ.edge (Γ.firstLeg dir r))) top ++
              partnerPair joinPoint (cornerSheet L act r true 0) top)))
    ∃ g : ∀ top, 𝟙_ C ⟶ wordObj obj (W top ++ Z top),
      (∀ top, IsCups (fun x => L.chord x) (pointCupAt θ S (pointLabel_chord lab))
        (W top ++ Z top) (g top)) ∧
      ν.mirrorRowWord e (pointLabel_joinPoint lab)
          (partnerCup θ S (pointLabel_joinPoint lab) L.isCurveFamily.involutive_join)
          (vertexCups L act dir lab r true) =
        (g false ≫ (appendIso obj (W false) (Z false)).hom ≫ (fiveIso obj _ _ _ _ _).hom ▷ _,
          g true ≫ (appendIso obj (W true) (Z true)).hom ≫ (fiveIso obj _ _ _ _ _).hom ▷ _) := by
  let _ := ν.realMonoidal
  intro obj Z W
  have hj' := L.isCurveFamily.involutive_join
  let R := fun top => ((Z top).map joinPoint).reverse
  have hZ : ∀ top, mirrorWord joinPoint (R top) = Z top := fun top => by
    simp [R, mirrorWord_eq, List.map_reverse, Function.comp_def, hj' _]
  have hbundle : ∀ (d : E) (top : Bool),
      partnerCup θ S (pointLabel_joinPoint (L := L) lab) hj' (bundleWord L act dir d top) = _ :=
    fun d top => partnerCup_eq_nestedPairs _ hj' (nodup_bundleWord _ _)
      fun _ => joinPoint_notMem_bundleWord L act dir
  have hcorner : ∀ (i : Fin 3) (top : Bool),
      partnerCup θ S (pointLabel_joinPoint (L := L) lab) hj' (cornerSheet L act r true i top) = _ :=
    fun i top => partnerCup_eq_nestedPairs _ hj' (nodup_cornerSheet _ _ _ _)
      fun _ => joinPoint_notMem_cornerSheet L act
  have hne : ∀ top, (Z top ++ R top).Nodup := fun top =>
    List.perm_append_comm.nodup_iff.1 (nodup_mirror_append hj'.injective (nodup_bundleWord _ _)
      fun _ => joinPoint_notMem_bundleWord L act dir)
  have hf := fun top => (isCups_vertexCups (T := T) (L := L) (act := act) (lab := lab) hdir hr
    (out := true) (iff_of_true ho rfl) top).2
  have key : ∀ (σ' : Γ.SidePoint L.mid L.corner → Γ.SidePoint L.mid L.corner)
      (hσ' : ∀ x, pointLabel L lab (σ' x) = opposite (pointLabel L lab x))
      (_ : (fun x => joinPoint (vertexChord L true (joinPoint x))) = σ') (l : _)
      (g : 𝟙_ C ⟶ wordObj obj l),
      IsCups (fun x => joinPoint (vertexChord L true (joinPoint x)))
          (pointCupAt θ S (pt_transpose (pointLabel_joinPoint lab)
            (pointLabel_vertexChord lab true))) l g →
        IsCups σ' (pointCupAt θ S hσ') l g := by
    rintro _ hσ' rfl l g h
    exact h
  have hcj := map_cupAt ν e (pointLabel_joinPoint (L := L) lab) hcup
  have hct := map_cupAt ν e
    (pt_transpose (pointLabel_joinPoint (L := L) lab) (pointLabel_vertexChord lab true)) hcup
  have hsheet := fun top => IsCups.exists_map_rootWord (pointLabel_joinPoint lab)
    (pointLabel_vertexChord lab true) hj' (involutive_vertexChord true) (hZ top)
    (adjointHom_nestedCap_eq_nestedPairs (pointLabel_joinPoint lab) hj' (hZ top) (hne top))
    (realFunctor T S) (fun x => e (pointLabel L lab x)) hcj hct
    (a := cornerSheet L act r true 0 top)
    (b := bundleWord L act dir (Γ.edge (Γ.firstLeg dir r)) top)
    (c := cornerSheet L act r true 1 top)
    (d := bundleWord L act dir (Γ.edge (Γ.secondLeg dir r)) top)
    (k := cornerSheet L act r true 2 top) (hf top) (mirrorWord_eq joinPoint _)
    (mirrorWord_eq joinPoint _) (mirrorWord_eq joinPoint _) (mirrorWord_eq joinPoint _)
    (mirrorWord_eq joinPoint _)
    (hcorner 0 top) (hbundle (Γ.edge (Γ.firstLeg dir r)) top) (hcorner 1 top)
    (hbundle (Γ.edge (Γ.secondLeg dir r)) top) (hcorner 2 top)
  obtain ⟨gb, hgb, eb⟩ := hsheet false
  obtain ⟨gt, hgt, et⟩ := hsheet true
  have hchord : (fun x => joinPoint (vertexChord L true (joinPoint x))) = fun x => L.chord x :=
    funext fun x => by simp [vertexChord, hj' _]
  exact ⟨fun top => match top with | false => gb | true => gt,
    fun top => match top with
      | false => key _ _ hchord _ _ hgb
      | true => key _ _ hchord _ _ hgt, Prod.ext eb et⟩

end Splittings.Vacuum

end LatticeConjectures.Skein
