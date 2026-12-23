import Canon.Lemmas.InfinityCat.KanExtension.Cells
import Canon.Lemmas.InfinityCat.KanExtension.GlueFamily
import Mathlib.AlgebraicTopology.Quasicategory.InnerFibration

/-!
# Extension of relative left Kan extensions

Let `p : X ⟶ S` be an inner fibration, `Y` a class of objects of a category `Q`, and `R` a
simplicial subset of the nerve of `Q × [k]` with the chains in `Y` and the chains missing a
time, closed under stairs and cones.  A map on `R` over a map on the whole nerve extends to it
as soon as at every outside object of time `0` it has a colimit cone over `p` on the objects of
`Y` over that object.  For `k = 0` this is the existence of relative left Kan extensions, for
`R` the chains in `Y` and the chains missing a time it is their universal property (Lurie,
*Higher topos theory*, Proposition 4.3.2.15).

## Main results

* `InfinityCat.KanExtension.exists_extension_of_cones`, `InfinityCat.KanExtension.exists_extension`
-/

universe v u

open CategoryTheory Simplicial SSet Opposite
open InfinityCat.NerveChain InfinityCat.Stair

namespace InfinityCat.KanExtension

variable {Q : Type (max u v)} [Category.{v} Q] {Y : Q → Prop} {k p r : ℕ}
  {R : (nerve (Q × Fin (k + 1))).Subcomplex}

/-- `R` contains the cones over its chains that start at an outside object of time `0`. -/
def IsConeClosed (Y : Q → Prop) (R : (nerve (Q × Fin (k + 1))).Subcomplex) : Prop :=
  ∀ (r : ℕ) (π : ComposableArrows (Q × Fin (k + 1)) r), IsStart Y π →
    (π : (nerve (Q × Fin (k + 1))) _⦋r⦌) ∈ R.obj (op ⦋r⦌) →
      Subcomplex.range (nerveMap (coneFunctor Y π)) ≤ R

/-- The chain spanning a cone is a face of every chain of the cone that hits all its vertices. -/
theorem exists_face_eq (π : ComposableArrows (Q × Fin (k + 1)) r)
    (x : ComposableArrows (Join (Below Y (π.obj 0).1) (Fin (r + 1))) p)
    (hx : ∀ l, ∃ i, x.obj i = .right l) :
    ∃ τ : Fin (r + 1) →o Fin (p + 1), (∀ l, x.obj (τ l) = .right l) ∧
      (nerve (Q × Fin (k + 1))).map (SimplexCategory.mkHom τ : ⦋r⦌ ⟶ ⦋p⦌).op
        ((nerveMap (coneFunctor Y π)).app (op ⦋p⦌) x) = π := by
  choose τ hτ using hx
  have hmono : Monotone τ := fun a b h ↦ by
    by_contra hlt
    have f : (Join.right b : Join (Below Y (π.obj 0).1) _) ⟶ .right a :=
      hτ b ▸ hτ a ▸ x.map (homOfLE (not_le.1 hlt).le)
    obtain rfl := le_antisymm h (leOfHom f.down)
    exact hlt le_rfl
  refine ⟨⟨τ, hmono⟩, hτ, ?_⟩
  refine ComposableArrows.ext (fun a ↦ congrArg (coneFunctor Y π).obj (hτ a)) fun i hi ↦ ?_
  have hi' : i < r := hi
  obtain ⟨_, e⟩ := mk_coneFunctor_map π (x.map (homOfLE (hmono (show (⟨i, by omega⟩ : Fin (r + 1)) ≤
    ⟨i + 1, by omega⟩ from Fin.le_def.2 (Nat.le_succ i))))) (hτ _) (hτ _)
  exact ((Arrow.mk_eq_mk_iff _ _).1 e).2.2

/-- A chain of the cone over a nondegenerate chain outside `R` that lies in the filtration misses
a vertex of that chain. -/
theorem mem_rim_of_mem_filtration (hR : IsStairClosed Y R)
    {π : ComposableArrows (Q × Fin (k + 1)) r} (hstart : IsStart Y π)
    (hπ : (π : (nerve (Q × Fin (k + 1))) _⦋r⦌) ∈ (nerve (Q × Fin (k + 1))).nonDegenerate r)
    (hπR : (π : (nerve (Q × Fin (k + 1))) _⦋r⦌) ∉ R.obj (op ⦋r⦌))
    (x : (nerve (Join (Below Y (π.obj 0).1) (Fin (r + 1)))) _⦋p⦌)
    (hx : (nerveMap (coneFunctor Y π)).app (op ⦋p⦌) x ∈ (filtration Y R r).obj (op ⦋p⦌)) :
    x ∈ (NerveCone.rim (Below Y (π.obj 0).1) r).obj (op ⦋p⦌) := by
  by_contra hrim
  have hall : ∀ l, ∃ i, (x : ComposableArrows _ p).obj i = .right l := fun l ↦ by
    by_contra hl
    exact hrim ⟨l, fun i hi ↦ hl ⟨i, hi⟩⟩
  obtain ⟨τ, hτ, hface⟩ := exists_face_eq π x hall
  rcases hx with (hlate | hR') | hsup
  · obtain ⟨i, hi⟩ := hall 0
    refine hlate i ?_ ?_
    · change ¬ Y ((coneFunctor Y π).obj ((x : ComposableArrows _ p).obj i)).1
      rw [hi]; exact hstart.1
    · change ((coneFunctor Y π).obj ((x : ComposableArrows _ p).obj i)).2 = 0
      rw [hi]; exact hstart.2
  · exact hπR (hface ▸ R.map _ hR')
  · simp only [Subfunctor.iSup_obj, Set.mem_iUnion] at hsup
    obtain ⟨⟨⟨s, π'⟩, hs, hstart'⟩, x', hx'⟩ := hsup
    have hc : (x' ⋙ coneFunctor Y π' : ComposableArrows (Q × Fin (k + 1)) p) =
        x ⋙ coneFunctor Y π := hx'
    rcases mem_or_factors hR π' x' with hl | ⟨β, θ, hb, -, -, hfac⟩
    · rw [show (nerveMap (coneFunctor Y π')).app (op ⦋p⦌) x' = _ from hx'] at hl
      rcases hl with hlate | hR'
      · obtain ⟨i, hi⟩ := hall 0
        refine hlate i ?_ ?_
        · change ¬ Y ((coneFunctor Y π).obj ((x : ComposableArrows _ p).obj i)).1
          rw [hi]; exact hstart.1
        · change ((coneFunctor Y π).obj ((x : ComposableArrows _ p).obj i)).2 = 0
          rw [hi]; exact hstart.2
      · exact hπR (hface ▸ R.map _ hR')
    rw [hc] at hb hfac
    -- the vertices of `π` come after the first outside position
    have hβ : ∀ l, β ≤ τ l := fun l ↦ le_trans (le_of_not_gt fun hlt ↦ hstart.1 (by
      have := hb.2 _ hlt
      change Y ((coneFunctor Y π).obj ((x : ComposableArrows _ p).obj (τ 0))).1 at this
      rwa [hτ 0] at this)) (τ.monotone (Fin.zero_le l))
    -- so `π` comes from the shorter chain
    obtain ⟨a, b, hab, heq⟩ : ∃ a b : Fin (r + 1), a < b ∧ θ (τ a) = θ (τ b) := by
      obtain ⟨a, b, hne, e⟩ := Fintype.exists_ne_map_eq_of_card_lt
        (fun l ↦ θ (τ l)) (by simp only [Fintype.card_fin]; simp only at hs; omega)
      rcases lt_or_gt_of_ne hne with h | h
      exacts [⟨a, b, h, e⟩, ⟨b, a, h, e.symm⟩]
    obtain ⟨a, rfl⟩ := Fin.exists_castSucc_eq.2 (Fin.ne_last_of_lt hab)
    obtain ⟨r, rfl⟩ : ∃ r', r = r' + 1 := ⟨r - 1, by have := a.isLt; omega⟩
    have heq' : θ (τ a.castSucc) = θ (τ a.succ) :=
      le_antisymm (θ.monotone (τ.monotone a.castSucc_le_succ))
        ((θ.monotone (τ.monotone (Fin.castSucc_lt_iff_succ_le.1 hab))).trans_eq heq.symm)
    refine (SSet.mem_nonDegenerate_iff_notMem_degenerate _ _).1 hπ
      ((NerveChain.mem_degenerate_iff _).2 ⟨a, ?_⟩)
    have e : ∀ (i j : Fin (r + 2)) (h : i ≤ j),
        arr π i j h = arr π' (θ (τ i)) (θ (τ j)) (θ.monotone (τ.monotone h)) := fun i j h ↦ by
      refine Eq.trans ?_ (hfac (τ i) (τ j) (τ.monotone h) (hβ i))
      conv_lhs => rw [← hface]
      rfl
    rw [e]
    refine (arr_congr π' rfl heq'.symm _ le_rfl).trans ((arr_self π' _).trans ?_)
    exact congrArg (fun z ↦ Arrow.mk (𝟙 z))
      (congrArg Comma.left (e a.castSucc a.castSucc le_rfl)).symm

/-- The cone at the vertex `0` of a cone is the cone over that vertex. -/
theorem inclZero_comp_coneFunctor (π : ComposableArrows (Q × Fin (k + 1)) r) :
    NerveCone.inclZero (Below Y (π.obj 0).1) r ⋙ coneFunctor Y π =
      coneFunctor Y (ComposableArrows.mk₀ (π.obj 0)) := by
  refine CategoryTheory.Functor.hext (fun A ↦ ?_) fun A B f ↦ ?_
  · rcases A with a | a <;> rfl
  · cases f with
    | left a b g => rfl
    | right a b g =>
      obtain rfl : a = b := Subsingleton.elim (α := Fin 1) _ _
      obtain rfl : g = 𝟙 a := Subsingleton.elim _ _
      exact heq_of_eq (π.map_id 0)
    | edge c d =>
      obtain rfl : d = 0 := Subsingleton.elim (α := Fin 1) _ _
      refine heq_of_eq (Prod.ext ?_ (Subsingleton.elim _ _))
      change c.hom ≫ (π.map (homOfLE (le_refl 0))).1 =
        c.hom ≫ ((ComposableArrows.mk₀ (π.obj 0)).map (homOfLE (le_refl 0))).1
      rw [show π.map (homOfLE (le_refl 0)) = 𝟙 _ from π.map_id 0]
      rfl

variable {X S : SSet.{max u v}} {q : X ⟶ S}

/-- One stage: a map on the filtration with colimit cones at the outside objects of time `0`
extends to the next stage. -/
theorem exists_step (hR : IsStairClosed Y R) (hclosed : IsConeClosed Y R)
    (v : nerve (Q × Fin (k + 1)) ⟶ S) (r : ℕ)
    (g : (filtration Y R (r + 1) : SSet.{max u v}) ⟶ X)
    (hgv : g ≫ q = (filtration Y R (r + 1)).ι ≫ v)
    (hg : ∀ (π : ComposableArrows (Q × Fin (k + 1)) 0) (hπ : IsStart Y π),
      NerveCone.IsColimitOver q (Subcomplex.lift (nerveMap (coneFunctor Y π))
        (range_le_filtration r.succ_pos hπ) ≫ g)) :
    ∃ g' : (filtration Y R (r + 2) : SSet.{max u v}) ⟶ X,
      Subcomplex.homOfLE (filtration_mono (Nat.le_succ _)) ≫ g' = g ∧
        g' ≫ q = (filtration Y R (r + 2)).ι ≫ v := by
  let ι' := {π : ComposableArrows (Q × Fin (k + 1)) (r + 1) // IsStart Y π ∧
    (π : (nerve (Q × Fin (k + 1))) _⦋r + 1⦌) ∈ (nerve (Q × Fin (k + 1))).nonDegenerate (r + 1) ∧
    (π : (nerve (Q × Fin (k + 1))) _⦋r + 1⦌) ∉ R.obj (op ⦋r + 1⦌)}
  have hfill : ∀ π : ι', ∃ G : nerve (Join (Below Y (π.1.obj 0).1) (Fin (r + 2))) ⟶ X,
      G ≫ q = nerveMap (coneFunctor Y π.1) ≫ v ∧
        ∀ d x (hx : (nerveMap (coneFunctor Y π.1)).app d x ∈ (filtration Y R (r + 1)).obj d),
          G.app d x = g.app d ⟨_, hx⟩ := by
    intro π
    let f : (NerveCone.rim (Below Y (π.1.obj 0).1) (r + 1) : SSet.{max u v}) ⟶ X :=
      Subcomplex.lift ((NerveCone.rim _ (r + 1)).ι ≫ nerveMap (coneFunctor Y π.1)) (by
        rintro ⟨⟨d⟩⟩ _ ⟨x, rfl⟩
        exact mem_filtration_of_missing hR x.1 x.2) ≫ g
    obtain ⟨G, hG, hGv⟩ := (hg (ComposableArrows.mk₀ (π.1.obj 0)) π.2.1) r f
      (nerveMap (coneFunctor Y π.1) ≫ v) (by
        exact (congrArg (Subcomplex.lift _ _ ≫ ·) hgv :)) (by
        ext d x
        refine congrArg (g.app d) (Subtype.ext ?_)
        exact congrArg (fun F : Join (Below Y (π.1.obj 0).1) (Fin 1) ⥤ Q × Fin (k + 1) ↦
          (nerveMap F).app d x) (inclZero_comp_coneFunctor π.1))
    refine ⟨G, hGv, fun ⟨⟨d⟩⟩ x hx ↦ ?_⟩
    have hrim := mem_rim_of_mem_filtration hR π.2.1 π.2.2.1 π.2.2.2 x hx
    exact (congrArg (fun φ ↦ φ.app _ ⟨x, hrim⟩) hG).trans rfl
  choose G hGv hGg using hfill
  obtain ⟨g', hg', -, hg'v⟩ := exists_glue_family (filtration Y R (r + 1))
    (fun π : ι' ↦ nerveMap (coneFunctor Y π.1)) g G q v hgv hGv hGg
    (fun π π' ⟨⟨d⟩⟩ x x' hx h ↦ by
      obtain ⟨e, rfl⟩ := eq_of_app_eq hR π.2.2.1 π'.2.2.1 π.2.1 x x' hx h
      obtain rfl : π = π' := Subtype.ext e
      rfl)
  have hle : filtration Y R (r + 2) ≤ filtration Y R (r + 1) ⊔
      ⨆ π : ι', Subcomplex.range (nerveMap (coneFunctor Y π.1)) := by
    refine sup_le (le_sup_left.trans le_sup_left) (iSup_le fun σ ↦ ?_)
    obtain ⟨⟨s, π⟩, hs, hπ⟩ := σ
    rcases Nat.lt_succ_iff_lt_or_eq.1 hs with hs' | rfl
    · exact (range_le_filtration hs' hπ).trans le_sup_left
    by_cases hπd : (π : (nerve (Q × Fin (k + 1))) _⦋r + 1⦌) ∈
        (nerve (Q × Fin (k + 1))).degenerate (r + 1)
    · exact (range_le_filtration_of_degenerate hR hπd).trans le_sup_left
    by_cases hπR : (π : (nerve (Q × Fin (k + 1))) _⦋r + 1⦌) ∈ R.obj (op ⦋r + 1⦌)
    · exact (hclosed _ π hπ hπR).trans (le_sup_right.trans (le_sup_left.trans le_sup_left))
    · exact le_sup_of_le_right (le_iSup (fun π : ι' ↦
        Subcomplex.range (nerveMap (coneFunctor Y π.1))) ⟨π, hπ,
          (SSet.mem_nonDegenerate_iff_notMem_degenerate _ _).2 hπd, hπR⟩)
  exact ⟨Subcomplex.homOfLE hle ≫ g', (Subcomplex.homOfLE_comp_assoc _ _ _).trans hg',
    by rw [Category.assoc, hg'v, Subcomplex.homOfLE_ι_assoc]⟩

/-- The zeroth stage: colimit cones at the outside objects of time `0`. -/
theorem exists_zero_step (hR : IsStairClosed Y R)
    (v : nerve (Q × Fin (k + 1)) ⟶ S) [InnerFibration q] (f : (R : SSet.{max u v}) ⟶ X)
    (hfv : f ≫ q = R.ι ≫ v)
    (F : ∀ π : ComposableArrows (Q × Fin (k + 1)) 0, IsStart Y π →
      (nerve (Join (Below Y (π.obj 0).1) (Fin 1)) ⟶ X))
    (hFv : ∀ π hπ, F π hπ ≫ q = nerveMap (coneFunctor Y π) ≫ v)
    (hFf : ∀ π hπ d x (hx : (nerveMap (coneFunctor Y π)).app d x ∈ R.obj d),
      (F π hπ).app d x = f.app d ⟨_, hx⟩) :
    ∃ g : (filtration Y R 1 : SSet.{max u v}) ⟶ X,
      Subcomplex.homOfLE (le_sup_right.trans le_sup_left) ≫ g = f ∧
        g ≫ q = (filtration Y R 1).ι ≫ v ∧
          ∀ (π : ComposableArrows (Q × Fin (k + 1)) 0) (hπ : IsStart Y π),
            Subcomplex.lift (nerveMap (coneFunctor Y π))
              (range_le_filtration Nat.one_pos hπ) ≫ g = F π hπ := by
  let A : (nerve (Q × Fin (k + 1))).Subcomplex := late Q Y k ⊔ R
  let e : ((base Q Y R) : SSet.{max u v}) ⟶ (R : SSet.{max u v}) :=
    Subcomplex.lift ((base Q Y R).ι ≫ A.ι) (by rintro d _ ⟨x, rfl⟩; exact x.2)
  have := (innerAnodyneExtensions_base hR) q (mem_innerFibrations q)
  have sq : CommSq (e ≫ f) (base Q Y R).ι q (A.ι ≫ v) := ⟨by
    rw [Category.assoc, hfv]; rfl⟩
  let f₁ : (A : SSet.{max u v}) ⟶ X := sq.lift
  have hf₁ : ∀ d (x : (nerve (Q × Fin (k + 1))).obj d) (hx : x ∈ R.obj d),
      f₁.app d ⟨x, Or.inr hx⟩ = f.app d ⟨x, hx⟩ := fun d x hx ↦
    congrArg (fun φ ↦ φ.app d (⟨⟨x, Or.inr hx⟩, hx⟩ : (base Q Y R : SSet.{max u v}).obj d))
      sq.fac_left
  let ι' := {π : ComposableArrows (Q × Fin (k + 1)) 0 // IsStart Y π}
  have hmem : ∀ (π : ι') d (x : (nerve (Join (Below Y (π.1.obj 0).1) (Fin 1))).obj d),
      (nerveMap (coneFunctor Y π.1)).app d x ∈ A.obj d →
        (nerveMap (coneFunctor Y π.1)).app d x ∈ R.obj d := by
    rintro π ⟨⟨d⟩⟩ x (hl | hr)
    · refine hR.mem_of_forall _ fun i ↦ ?_
      by_contra hY
      rcases hxi : (x : ComposableArrows _ _).obj i with a | a
      · refine hY ?_
        change Y ((coneFunctor Y π.1).obj ((x : ComposableArrows _ _).obj i)).1
        rw [hxi]; exact a.left.property
      · refine hl i hY ?_
        change ((coneFunctor Y π.1).obj ((x : ComposableArrows _ _).obj i)).2 = 0
        rw [hxi, coneFunctor_obj_right, Subsingleton.elim (α := Fin 1) a 0]
        exact π.2.2
    · exact hr
  obtain ⟨g, hg, hgF, hgv⟩ := exists_glue_family A
    (fun π : ι' ↦ nerveMap (coneFunctor Y π.1)) f₁ (fun π ↦ F π.1 π.2) q v sq.fac_right
    (fun π ↦ hFv π.1 π.2)
    (fun π d x hx ↦ (hFf π.1 π.2 d x (hmem π d x hx)).trans (hf₁ d _ (hmem π d x hx)).symm)
    (fun π π' ⟨⟨d⟩⟩ x x' hx h ↦ by
      have hx' : (nerveMap (coneFunctor Y π.1)).app (op ⦋d⦌) x ∉
          (filtration Y R 0).obj (op ⦋d⦌) := by
        rintro (hA | hsup)
        · exact hx hA
        · simp only [Subfunctor.iSup_obj, Set.mem_iUnion] at hsup
          obtain ⟨σ, -⟩ := hsup
          exact absurd σ.2.1 (Nat.not_lt_zero _)
      obtain ⟨e, rfl⟩ := eq_of_app_eq hR
        (by rw [SSet.nondegenerate_zero]; exact Set.mem_univ _)
        (by rw [SSet.nondegenerate_zero]; exact Set.mem_univ _) π.2 x x' hx' h
      obtain rfl : π = π' := Subtype.ext e
      rfl)
  have hle : filtration Y R 1 ≤ A ⊔ ⨆ π : ι', Subcomplex.range (nerveMap (coneFunctor Y π.1)) := by
    refine sup_le le_sup_left (iSup_le fun σ ↦ ?_)
    obtain ⟨⟨s, π⟩, hs, hπ⟩ := σ
    obtain rfl : s = 0 := Nat.lt_one_iff.1 hs
    exact le_sup_of_le_right (le_iSup (fun π : ι' ↦
      Subcomplex.range (nerveMap (coneFunctor Y π.1))) ⟨π, hπ⟩)
  have hlift (π : ι') : Subcomplex.lift (nerveMap (coneFunctor Y π.1))
        (range_le_filtration (Y := Y) (R := R) Nat.one_pos π.2) ≫ Subcomplex.homOfLE hle =
      Subcomplex.lift (nerveMap (coneFunctor Y π.1)) (le_sup_of_le_right (le_iSup (fun π : ι' ↦
        Subcomplex.range (nerveMap (coneFunctor Y π.1))) π)) := rfl
  refine ⟨Subcomplex.homOfLE hle ≫ g, ?_, by rw [Category.assoc, hgv, Subcomplex.homOfLE_ι_assoc],
    fun π hπ ↦ ((reassoc_of% hlift) ⟨π, hπ⟩ g).trans (hgF ⟨π, hπ⟩)⟩
  ext d x
  exact (congrArg (fun φ ↦ φ.app d ⟨x.1, Or.inr x.2⟩) hg).trans (hf₁ d x.1 x.2)

/-- A map on a part closed under stairs and cones extends with given colimit cones at the outside
objects of time `0`. -/
theorem exists_extension_of_cones [InnerFibration q] (hR : IsStairClosed Y R)
    (hclosed : IsConeClosed Y R)
    (f : (R : SSet.{max u v}) ⟶ X) (v : nerve (Q × Fin (k + 1)) ⟶ S) (hfv : f ≫ q = R.ι ≫ v)
    (F : ∀ π : ComposableArrows (Q × Fin (k + 1)) 0, IsStart Y π →
      (nerve (Join (Below Y (π.obj 0).1) (Fin 1)) ⟶ X))
    (hFv : ∀ π hπ, F π hπ ≫ q = nerveMap (coneFunctor Y π) ≫ v)
    (hF : ∀ π hπ, NerveCone.IsColimitOver q (F π hπ))
    (hFf : ∀ π hπ d x (hx : (nerveMap (coneFunctor Y π)).app d x ∈ R.obj d),
      (F π hπ).app d x = f.app d ⟨_, hx⟩) :
    ∃ G : nerve (Q × Fin (k + 1)) ⟶ X, R.ι ≫ G = f ∧ G ≫ q = v ∧
      ∀ π hπ, nerveMap (coneFunctor Y π) ≫ G = F π hπ := by
  classical
  obtain ⟨g₁, hg₁f, hg₁v, hg₁⟩ := exists_zero_step hR v f hfv F hFv hFf
  let P : ∀ r, ((filtration Y R (r + 1) : SSet.{max u v}) ⟶ X) → Prop := fun r g ↦
    g ≫ q = (filtration Y R (r + 1)).ι ≫ v ∧
      ∀ (π : ComposableArrows (Q × Fin (k + 1)) 0) (hπ : IsStart Y π),
        NerveCone.IsColimitOver q (Subcomplex.lift (nerveMap (coneFunctor Y π))
          (range_le_filtration r.succ_pos hπ) ≫ g)
  have hlift (r : ℕ) {π : ComposableArrows (Q × Fin (k + 1)) 0} (hπ : IsStart Y π) :
      Subcomplex.lift (nerveMap (coneFunctor Y π))
          (range_le_filtration (Y := Y) (R := R) r.succ_pos hπ) ≫
        Subcomplex.homOfLE (filtration_mono (Nat.le_succ _)) =
      Subcomplex.lift (nerveMap (coneFunctor Y π)) (range_le_filtration (r + 1).succ_pos hπ) := rfl
  have hstep : ∀ r (g : {g // P r g}), ∃ g' : {g' // P (r + 1) g'},
      Subcomplex.homOfLE (filtration_mono (Nat.le_succ _)) ≫ g'.1 = g.1 := fun r g ↦ by
    obtain ⟨g', hg', hg'v⟩ := exists_step hR hclosed v r g.1 g.2.1 g.2.2
    refine ⟨⟨g', hg'v, fun π hπ ↦ ?_⟩, hg'⟩
    rw [← hlift r hπ, Category.assoc, hg']
    exact g.2.2 π hπ
  choose next hnext using hstep
  let g : ∀ r, {g // P r g} :=
    Nat.rec ⟨g₁, hg₁v, fun π hπ ↦ (hg₁ π hπ).symm ▸ hF π hπ⟩ next
  have hcompat : ∀ r s, r ≤ s → ∀ d (x : (nerve (Q × Fin (k + 1))).obj d)
      (hx : x ∈ (filtration Y R (r + 1)).obj d) (hx' : x ∈ (filtration Y R (s + 1)).obj d),
      (g s).1.app d ⟨x, hx'⟩ = (g r).1.app d ⟨x, hx⟩ := by
    intro r s hrs
    induction hrs with
    | refl => exact fun d x hx hx' ↦ rfl
    | @step s h ih =>
      intro d x hx hx'
      have hxs : x ∈ (filtration Y R (s + 1)).obj d :=
        filtration_mono (Nat.succ_le_succ h) d hx
      rw [← ih d x hx hxs]
      exact congrArg (fun φ ↦ φ.app d ⟨x, hxs⟩) (hnext s (g s))
  have hmem : ∀ d (x : (nerve (Q × Fin (k + 1))).obj d),
      x ∈ (filtration Y R (d.unop.len + 1)).obj d := fun d x ↦ mem_filtration_self hR x
  let G : nerve (Q × Fin (k + 1)) ⟶ X :=
    { app := fun d ↦ ↾fun x ↦ (g d.unop.len).1.app d ⟨x, hmem d x⟩
      naturality := fun d d' θ ↦ by
        refine ConcreteCategory.hom_ext _ _ fun x ↦ ?_
        change (g d'.unop.len).1.app d' ⟨_, _⟩ = X.map θ ((g d.unop.len).1.app d _)
        have h : ∀ r, ∀ hr : d.unop.len ≤ r, (g d.unop.len).1.app d ⟨x, hmem d x⟩ =
            (g r).1.app d ⟨x, filtration_mono (Nat.succ_le_succ hr) d (hmem d x)⟩ :=
          fun r hr ↦ (hcompat _ _ hr d x _ _).symm
        rw [h (max d.unop.len d'.unop.len) (le_max_left _ _)]
        exact ((hcompat d'.unop.len (max d.unop.len d'.unop.len) (le_max_right _ _) d' _ _
          (filtration_mono (Nat.succ_le_succ (le_max_right _ _)) d' (hmem d' _))).symm.trans
          (NatTrans.naturality_apply (g (max d.unop.len d'.unop.len)).1 θ
            ⟨x, filtration_mono (Nat.succ_le_succ (le_max_left _ _)) d (hmem d x)⟩)) }
  have hG : ∀ r d (x : (nerve (Q × Fin (k + 1))).obj d) (hx : x ∈ (filtration Y R (r + 1)).obj d),
      G.app d x = (g r).1.app d ⟨x, hx⟩ := fun r d x hx ↦ by
    change (g d.unop.len).1.app d _ = _
    rw [← hcompat d.unop.len (max d.unop.len r) (le_max_left _ _) d x _
      (filtration_mono (Nat.succ_le_succ (le_max_left _ _)) d (hmem d x))]
    exact hcompat r (max d.unop.len r) (le_max_right _ _) d x hx _
  refine ⟨G, ?_, ?_, fun π hπ ↦ ?_⟩
  · ext d x
    exact (hG 0 d x.1 (Or.inl (Or.inr x.2))).trans (congrArg (fun φ ↦ φ.app d x) hg₁f)
  · ext d x
    exact congrArg (fun φ ↦ φ.app d ⟨x, hmem d x⟩) (g d.unop.len).2.1
  · rw [← hg₁ π hπ]
    ext d x
    exact hG 0 d _ (range_le_filtration Nat.one_pos hπ d ⟨x, rfl⟩)

/-- **Extension of relative left Kan extensions.** A map on a part closed under stairs and cones
extends, with colimit cones at the outside objects of time `0`, as soon as it has them there. -/
theorem exists_extension [InnerFibration q] (hR : IsStairClosed Y R) (hclosed : IsConeClosed Y R)
    (f : (R : SSet.{max u v}) ⟶ X) (v : nerve (Q × Fin (k + 1)) ⟶ S) (hfv : f ≫ q = R.ι ≫ v)
    (hcone : ∀ π : ComposableArrows (Q × Fin (k + 1)) 0, IsStart Y π →
      ∃ F : nerve (Join (Below Y (π.obj 0).1) (Fin 1)) ⟶ X,
        F ≫ q = nerveMap (coneFunctor Y π) ≫ v ∧ NerveCone.IsColimitOver q F ∧
          ∀ d x (hx : (nerveMap (coneFunctor Y π)).app d x ∈ R.obj d),
            F.app d x = f.app d ⟨_, hx⟩) :
    ∃ G : nerve (Q × Fin (k + 1)) ⟶ X, R.ι ≫ G = f ∧ G ≫ q = v ∧
      ∀ π : ComposableArrows (Q × Fin (k + 1)) 0, IsStart Y π →
        NerveCone.IsColimitOver q (nerveMap (coneFunctor Y π) ≫ G) := by
  choose F hFv hF hFf using hcone
  obtain ⟨G, hG, hGv, hGF⟩ := exists_extension_of_cones hR hclosed f v hfv F hFv hF hFf
  exact ⟨G, hG, hGv, fun π hπ ↦ (hGF π hπ).symm ▸ hF π hπ⟩

end InfinityCat.KanExtension
