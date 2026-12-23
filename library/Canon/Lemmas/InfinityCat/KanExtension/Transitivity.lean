import Canon.Lemmas.InfinityCat.KanExtension.JoinFilling
import Mathlib.Data.Finset.Sort

/-!
# Transitivity of colimit cones along left Kan extensions

Let `P` be a class of objects of `K`, with full subcategory `K₀`, and `q` an inner fibration.  A
cone on `K` whose restriction is a colimit cone at every object outside `P` is a colimit cone if
its restriction to `K₀` is one, and conversely over a quasicategory; a cone on `K₀` extends to
`K` over a given base with given restriction to `K` (Lurie, *Higher topos theory*, Lemma
4.3.2.7).  Colimit cones do not change under isomorphisms of the index category.

## Main results

* `InfinityCat.NerveCone.isColimitOver_comp_iff`: invariance under isomorphisms.
* `InfinityCat.KanExtension.isColimitOver_of_restriction`,
  `InfinityCat.KanExtension.isColimitOver_restriction`,
  `InfinityCat.KanExtension.isColimitOver_restriction_iff`: transitivity.
* `InfinityCat.KanExtension.exists_cone_extension`: existence.
-/

universe v u

open CategoryTheory Simplicial SSet Opposite
open InfinityCat.JoinChains

namespace InfinityCat

namespace NerveCone

variable {K K' : Type (max u v)} [Category.{v} K] [Category.{v} K'] {X S : SSet.{max u v}}
  {q : X ⟶ S} {F : nerve (Join K (Fin 1)) ⟶ X}

/-- A colimit cone pulls back along an isomorphism of index categories. -/
theorem IsColimitOver.comp_inverse (e : K' ⥤ K) (e' : K ⥤ K') (he : e ⋙ e' = 𝟭 K')
    (he' : e' ⋙ e = 𝟭 K) (hF : IsColimitOver q F) :
    IsColimitOver q (nerveMap (Join.mapPair e (𝟭 (Fin 1))) ≫ F) := by
  intro r f w hfw hf
  let J : nerve (Join K (Fin (r + 2))) ⟶ nerve (Join K' (Fin (r + 2))) :=
    nerveMap (Join.mapPair e' (𝟭 _))
  have hJ : ∀ (d : SimplexCategoryᵒᵖ) (x : (nerve (Join K (Fin (r + 2)))).obj d),
      x ∈ (rim K (r + 1)).obj d → J.app d x ∈ (rim K' (r + 1)).obj d := fun d x ⟨l, hl⟩ ↦
    ⟨l, fun i h ↦ hl i (by
      change (Join.mapPair e' (𝟭 (Fin (r + 2)))).obj
        ((x : ComposableArrows _ _).obj i) = _ at h
      rcases ex : (x : ComposableArrows _ _).obj i with a | b <;> rw [ex] at h
      · cases h
      · exact congrArg Join.right (Join.right.inj h))⟩
  let f' : (rim K (r + 1) : SSet.{max u v}) ⟶ X :=
    Subcomplex.lift ((rim K (r + 1)).ι ≫ J)
      (by rintro d _ ⟨x, rfl⟩; exact hJ d x.1 x.2) ≫ f
  obtain ⟨G, hG, hGq⟩ := hF r f' (J ≫ w)
    (by rw [Category.assoc, hfw]; rfl)
    (by
      ext d x
      let x' : ComposableArrows (Join K (Fin 1)) d.unop.len := x
      refine Eq.trans ?_ ((congrArg (fun ψ ↦ ψ.app d (x' ⋙ Join.mapPair e' (𝟭 _))) hf).trans ?_)
      · exact congrArg (f.app d) (Subtype.ext
          (congrArg (fun G ↦ x' ⋙ G) (inclZero_comp_mapPair e')))
      · refine (congrArg (fun G ↦ F.app d (x' ⋙ G))
          ((mapPair_comp e' (𝟭 _) e (𝟭 _)).trans ?_)).trans
            (congrArg (F.app d) (Functor.comp_id x'))
        rw [he', Functor.comp_id]
        exact mapPair_id K (Fin 1))
  refine ⟨nerveMap (Join.mapPair e (𝟭 _)) ≫ G, ?_, ?_⟩
  · ext d ⟨x, hx⟩
    let x' : ComposableArrows (Join K' (Fin (r + 2))) d.unop.len := x
    have hx' : x' ⋙ Join.mapPair e (𝟭 _) ∈ (rim K (r + 1)).obj d := by
      obtain ⟨l, hl⟩ := hx
      refine ⟨l, fun i h ↦ hl i ?_⟩
      change (Join.mapPair e (𝟭 (Fin (r + 2)))).obj (x'.obj i) = _ at h
      rcases ex : x'.obj i with a | b <;> rw [ex] at h
      · cases h
      · exact congrArg Join.right (Join.right.inj h)
    refine (congrArg (fun ψ ↦ ψ.app d ⟨_, hx'⟩) hG).trans (congrArg (f.app d) (Subtype.ext ?_))
    change (x' ⋙ Join.mapPair e (𝟭 _)) ⋙ Join.mapPair e' (𝟭 _) = x'
    rw [Functor.assoc x', mapPair_comp, he, Functor.comp_id, mapPair_id, Functor.comp_id]
  · rw [Category.assoc, hGq, ← Category.assoc]
    ext d x
    let x' : ComposableArrows (Join K' (Fin (r + 2))) d.unop.len := x
    change w.app d ((x' ⋙ Join.mapPair e (𝟭 _)) ⋙ Join.mapPair e' (𝟭 _)) = w.app d x'
    rw [Functor.assoc x', mapPair_comp, he, Functor.comp_id, mapPair_id, Functor.comp_id]

/-- Colimit cones do not change under isomorphisms of index categories. -/
theorem isColimitOver_comp_iff (e : K' ⥤ K) [e.Full] [e.Faithful]
    (he : Function.Bijective e.obj) :
    IsColimitOver q (nerveMap (Join.mapPair e (𝟭 (Fin 1))) ≫ F) ↔ IsColimitOver q F := by
  obtain ⟨e', he'⟩ := exists_comp_eq e (𝟭 K) fun c ↦ he.2 c
  have he'' : e ⋙ e' = 𝟭 K' := comp_cancel (Φ := e) he.1 (by
    rw [Functor.assoc, he', Functor.comp_id, Functor.id_comp])
  refine ⟨fun h ↦ ?_, fun h ↦ h.comp_inverse e e' he'' he'⟩
  have := h.comp_inverse e' e he' he''
  rwa [← Category.assoc, show nerveMap (Join.mapPair e' (𝟭 (Fin 1))) ≫
    nerveMap (Join.mapPair e (𝟭 (Fin 1))) = 𝟙 _ from by
      ext d x
      let x' : ComposableArrows (Join K (Fin 1)) d.unop.len := x
      change (x' ⋙ Join.mapPair e' (𝟭 _)) ⋙ Join.mapPair e (𝟭 _) = x'
      rw [Functor.assoc x', mapPair_comp, he', Functor.comp_id, mapPair_id, Functor.comp_id],
    Category.id_comp] at this

end NerveCone

namespace KanExtension

variable {K : Type (max u v)} [Category.{v} K] {P : K → Prop} {n : ℕ}
  {X S : SSet.{max u v}} {q : X ⟶ S}

variable (P n) in
/-- The objects of `P` over an object, inside the join with `[n]`. -/
def belowLeft (w : K) : Below P w ⥤ Below (InPart P (n := n)) (Join.left w) where
  obj a := CostructuredArrow.mk (Y := ⟨Join.left a.left.obj, a.left.property⟩)
    ((Join.inclLeft K (Fin (n + 1))).map a.hom)
  map φ := CostructuredArrow.homMk
    (ObjectProperty.homMk ((Join.inclLeft K (Fin (n + 1))).map φ.left.hom))
    (((Join.inclLeft K (Fin (n + 1))).map_comp _ _).symm.trans
      (congrArg (Join.inclLeft K (Fin (n + 1))).map (CostructuredArrow.w φ)))

instance belowLeftFaithful (w : K) : (belowLeft P n w).Faithful where
  map_injective h := CostructuredArrow.hom_ext _ _ (ObjectProperty.hom_ext _
    (congrArg (fun φ ↦ φ.left.hom.down) h))

instance belowLeftFull (w : K) : (belowLeft P n w).Full where
  map_surjective ψ := ⟨CostructuredArrow.homMk (ObjectProperty.homMk ψ.left.hom.down)
    (congrArg ULift.down (CostructuredArrow.w ψ)), CostructuredArrow.hom_ext _ _ rfl⟩

/-- Only objects of `K` lie over an object of `K`. -/
theorem belowLeft_bijective (w : K) : Function.Bijective (belowLeft P n w).obj := by
  constructor
  · intro a b h
    obtain ⟨⟨a, ha⟩, f, rfl⟩ := a.mk_surjective
    obtain ⟨⟨b, hb⟩, g, rfl⟩ := b.mk_surjective
    obtain rfl : a = b := Join.left.inj (congrArg (fun z ↦ z.left.obj) h)
    obtain rfl : f = g :=
      congrArg ULift.down (eq_of_heq (congr_arg_heq (fun z ↦ Comma.hom z) h))
    rfl
  · intro b
    obtain ⟨⟨z, hz⟩, f, rfl⟩ := b.mk_surjective
    cases z with
    | left a =>
      exact ⟨CostructuredArrow.mk (S := ObjectProperty.ι P)
        (Y := (⟨a, hz⟩ : ObjectProperty.FullSubcategory P)) f.down, rfl⟩
    | right l => exact (Join.false_of_right_to_left f).elim

/-- The cone at an object of `K` inside the join. -/
theorem mapPair_belowLeft_comp_cone (w : K) :
    Join.mapPair (belowLeft P n w) (𝟭 (Fin 1)) ⋙
        cone (InPart P (n := n)) (ComposableArrows.mk₀ (Join.left w)) =
      cone P (ComposableArrows.mk₀ w) ⋙ Join.inclLeft K (Fin (n + 1)) := by
  refine CategoryTheory.Functor.hext (fun z ↦ ?_) fun z z' φ ↦ ?_
  · cases z <;> rfl
  · cases φ <;> rfl

/-- A map given on a part of the nerve of `K ⋆ [n]` with the chains in `P` and those in `K`, and
closed under cones, extends if its restriction to `K` has colimit cones outside `P`. -/
theorem exists_extension_join [InnerFibration q]
    (R : (nerve (Join K (Fin (n + 1)))).Subcomplex) (hP : onPart n P ≤ R)
    (hleft : onRight K ∅ ≤ R)
    (hclosed : ∀ (r : ℕ) (x : ComposableArrows (Join K (Fin (n + 1))) r), ¬ InPart P (x.obj 0) →
      (x : (nerve (Join K (Fin (n + 1)))) _⦋r⦌) ∈ R.obj (op ⦋r⦌) →
        Subcomplex.range (nerveMap (cone (InPart P) x)) ≤ R)
    (f : (R : SSet.{max u v}) ⟶ X) (v : nerve (Join K (Fin (n + 1))) ⟶ S) (hfv : f ≫ q = R.ι ≫ v)
    (f₁ : nerve K ⟶ X)
    (hf₁ : ∀ d x (hx : (nerveMap (Join.inclLeft K (Fin (n + 1)))).app d x ∈ R.obj d),
      f.app d ⟨_, hx⟩ = f₁.app d x)
    (hw : ∀ w, ¬ P w →
      NerveCone.IsColimitOver q (nerveMap (cone P (ComposableArrows.mk₀ w)) ≫ f₁)) :
    ∃ G : nerve (Join K (Fin (n + 1))) ⟶ X, R.ι ≫ G = f ∧ G ≫ q = v := by
  have hcone : ∀ b : Join K (Fin (n + 1)), ¬ InPart P b →
      Subcomplex.range (nerveMap (cone (InPart P) (ComposableArrows.mk₀ b))) ≤ R := fun b hb ↦
    (range_cone_le_onRight (ComposableArrows.mk₀ b) hb fun i l hl ↦ absurd (by
      change b = _ at hl; rw [hl]; trivial) hb).trans hleft
  obtain ⟨G, hG, hGv, -⟩ := exists_extension_single (q := q) (Y := InPart P) R
    (fun x hx ↦ hP _ hx) hclosed f v hfv fun b hb ↦ by
    refine ⟨Subcomplex.lift (nerveMap (cone (InPart P) (ComposableArrows.mk₀ b))) (hcone b hb) ≫ f,
      (Category.assoc _ _ _).trans (congrArg
        (Subcomplex.lift (nerveMap (cone (InPart P) (ComposableArrows.mk₀ b))) (hcone b hb) ≫ ·)
          hfv), ?_, fun d x hx ↦ rfl⟩
    rcases b with w | l
    · refine (NerveCone.isColimitOver_comp_iff (belowLeft P n w) (belowLeft_bijective w)).1 ?_
      refine Eq.mp (congrArg (NerveCone.IsColimitOver q) ?_) (hw w hb)
      ext d x
      let x' : ComposableArrows (Join (Below P w) (Fin 1)) d.unop.len := x
      have e : (x' ⋙ cone P (ComposableArrows.mk₀ w)) ⋙ Join.inclLeft K (Fin (n + 1)) =
          (x' ⋙ Join.mapPair (belowLeft P n w) (𝟭 _)) ⋙
            cone (InPart P) (ComposableArrows.mk₀ (Join.left w)) :=
        congrArg (fun G ↦ x' ⋙ G) (mapPair_belowLeft_comp_cone w).symm
      have hx : (nerveMap (Join.inclLeft K (Fin (n + 1)))).app d
          (x' ⋙ cone P (ComposableArrows.mk₀ w)) ∈ R.obj d := by
        change (x' ⋙ cone P (ComposableArrows.mk₀ w)) ⋙ Join.inclLeft K (Fin (n + 1)) ∈ R.obj d
        rw [e]
        exact hcone _ hb d ⟨x' ⋙ Join.mapPair (belowLeft P n w) (𝟭 _), rfl⟩
      exact (hf₁ d _ hx).symm.trans (congrArg (f.app d) (Subtype.ext e))
    · exact absurd trivial hb
  exact ⟨G, hG, hGv⟩

variable (F : nerve (Join K (Fin 1)) ⟶ X)

/-- The maps on the nerve of `K` of a map on a rim that restricts to a cone. -/
theorem app_inclLeft_eq {r : ℕ} (f : (NerveCone.rim K (r + 1) : SSet.{max u v}) ⟶ X)
    (hf : NerveCone.toRim r ≫ f = F) (d : SimplexCategoryᵒᵖ) (x : (nerve K).obj d)
    (hx : (nerveMap (Join.inclLeft K (Fin (r + 2)))).app d x ∈ (NerveCone.rim K (r + 1)).obj d) :
    f.app d ⟨_, hx⟩ = F.app d ((nerveMap (Join.inclLeft K (Fin 1))).app d x) := by
  refine Eq.trans ?_ (congrArg (fun ψ ↦ ψ.app d
    ((nerveMap (Join.inclLeft K (Fin 1))).app d x)) hf)
  exact congrArg (f.app d) (Subtype.ext (congrArg (fun G ↦ (x : ComposableArrows K _) ⋙ G)
    (inclLeft_comp_mapPair (𝟭 K) ((Functor.const (Fin 1)).obj (0 : Fin (r + 2))))).symm)

/-- A left Kan extended cone is a colimit cone if its restriction is one. -/
theorem isColimitOver_of_restriction [InnerFibration q]
    (hw : ∀ w, ¬ P w → NerveCone.IsColimitOver q
      (nerveMap (cone P (ComposableArrows.mk₀ w)) ≫ nerveMap (Join.inclLeft K (Fin 1)) ≫ F))
    (h0 : NerveCone.IsColimitOver q (nerveMap (part 0 P) ≫ F)) :
    NerveCone.IsColimitOver q F := by
  intro r f w hfw hf
  let φ := nerveMap (part (r + 1) P)
  let rim0 := NerveCone.rim (ObjectProperty.FullSubcategory P) (r + 1)
  have hrim : ∀ d y, y ∈ rim0.obj d ↔ φ.app d y ∈ (NerveCone.rim K (r + 1)).obj d := fun d y ↦ by
    refine exists_congr fun l ↦ forall_congr' fun i ↦ not_congr ?_
    change _ ↔ (part (r + 1) P).obj ((y : ComposableArrows _ _).obj i) = _
    exact ⟨fun h ↦ congrArg (part (r + 1) P).obj h,
      fun h ↦ part_obj_injective P (a₂ := Join.right l) h⟩
  let f0 : (rim0 : SSet.{max u v}) ⟶ X :=
    Subcomplex.lift (rim0.ι ≫ φ) (by rintro d _ ⟨y, rfl⟩; exact (hrim d y.1).1 y.2) ≫ f
  obtain ⟨G0, hG0, hG0w⟩ := h0 r f0 (φ ≫ w) (by rw [Category.assoc, hfw]; rfl) (by
    rw [← hf]
    ext d y
    exact congrArg (f.app d) (Subtype.ext (congrArg
      (fun G ↦ (y : ComposableArrows _ d.unop.len) ⋙ G)
      (inclZero_comp_mapPair (n := r + 1) (ObjectProperty.ι P)))))
  obtain ⟨g, hgA, hgB, hgw⟩ := exists_glue_family (NerveCone.rim K (r + 1)) (fun _ : Unit ↦ φ)
    f (fun _ ↦ G0) q w hfw (fun _ ↦ hG0w)
    (fun _ d y hy ↦ congrArg (fun ψ ↦ ψ.app d ⟨y, (hrim d y).2 hy⟩) hG0)
    (fun _ _ d y y' _ e ↦ by obtain rfl := nerveMap_part_injective P d e; rfl)
  have hleft : onRight K ∅ ≤ NerveCone.rim K (r + 1) :=
    fun d x hx ↦ (mem_rim_iff x).2 ⟨0, fun i l hl ↦ absurd (hx i l hl) id⟩
  obtain ⟨G, hG, hGw⟩ := exists_extension_join _ (P := P)
    (range_nerveMap_part.symm.le.trans (le_trans (le_iSup (fun _ : Unit ↦ Subcomplex.range φ) ())
      le_sup_right))
    (hleft.trans le_sup_left) (fun m x hx0 hx ↦ by
      rcases hx with hx | hx
      · obtain ⟨l, hl⟩ := (mem_rim_iff _).1 hx
        exact (range_cone_le_onRight x hx0 hl).trans
          (le_trans (fun d y hy ↦ (mem_rim_iff y).2 ⟨l, hy⟩) le_sup_left)
      · rw [iSup_const, range_nerveMap_part] at hx
        exact absurd (hx 0) hx0)
    g w hgw (nerveMap (Join.inclLeft K (Fin 1)) ≫ F) (fun d x hx ↦ by
      have hx' : (nerveMap (Join.inclLeft K (Fin (r + 2)))).app d x ∈
          (NerveCone.rim K (r + 1)).obj d := hleft d fun i l hl ↦ by cases hl
      refine Eq.trans ?_ (app_inclLeft_eq F f hf d x hx')
      exact congrArg (fun ψ ↦ ψ.app d ⟨_, hx'⟩) hgA) hw
  refine ⟨G, ?_, hGw⟩
  rw [← hgA, ← hG]
  rfl

/-- A map given on a part of the nerve of `K ⋆ [n]` with the chains that have at most `m`
vertices in `[n]` extends to those that have `m + 1` of them. -/
theorem exists_onRight_step [InnerFibration q] {m : ℕ} (hm : m + 1 ≤ n)
    (T : (nerve (Join K (Fin (n + 1)))).Subcomplex)
    (hP : ∀ d y, y ∈ (onPart n P).obj d → y ∈ (NerveCone.rim K n).obj d → y ∈ T.obj d)
    (hsmall : ∀ t : Finset (Fin (n + 1)), t.card ≤ m → onRight K ↑t ≤ T)
    (hclosed : ∀ (k : ℕ) (x : ComposableArrows (Join K (Fin (n + 1))) k),
      ¬ InPart P (x.obj 0) → (x : (nerve (Join K (Fin (n + 1)))) _⦋k⦌) ∈ T.obj (op ⦋k⦌) →
        ∃ t : Finset (Fin (n + 1)), (∀ i l, x.obj i = .right l → l ∈ t) ∧ onRight K ↑t ≤ T)
    (h : (T : SSet.{max u v}) ⟶ X) (w : nerve (Join K (Fin (n + 1))) ⟶ S)
    (hhw : h ≫ q = T.ι ≫ w) (f₁ : nerve K ⟶ X)
    (hf₁ : ∀ d x (hx : (nerveMap (Join.inclLeft K (Fin (n + 1)))).app d x ∈ T.obj d),
      h.app d ⟨_, hx⟩ = f₁.app d x)
    (hw : ∀ b, ¬ P b →
      NerveCone.IsColimitOver q (nerveMap (cone P (ComposableArrows.mk₀ b)) ≫ f₁))
    (T' : (nerve (Join K (Fin (n + 1)))).Subcomplex)
    (hT' : T' ≤ T ⊔ ⨆ s : {s : Finset (Fin (n + 1)) // s.card = m + 1}, onRight K ↑s.1)
    (hTT' : T ≤ T') :
    ∃ h' : (T' : SSet.{max u v}) ⟶ X, h' ≫ q = T'.ι ≫ w ∧ Subcomplex.homOfLE hTT' ≫ h' = h := by
  let I := {s : Finset (Fin (n + 1)) // s.card = m + 1}
  let ψ : ∀ _ : I, Join K (Fin (m + 1)) ⥤ Join K (Fin (n + 1)) := fun s ↦
    Join.mapPair (𝟭 K) (s.1.orderEmbOfFin s.2).monotone.functor
  have hψfull : ∀ s : I, (ψ s).Full := fun s ↦ by
    have : (s.1.orderEmbOfFin s.2).monotone.functor.Full :=
      ⟨fun {a b} f ↦ ⟨homOfLE ((s.1.orderEmbOfFin s.2).le_iff_le.1 (leOfHom f)),
        Subsingleton.elim _ _⟩⟩
    exact mapPairFull _ _
  have hψfaith : ∀ s : I, (ψ s).Faithful := fun s ↦ by
    have : (s.1.orderEmbOfFin s.2).monotone.functor.Faithful := ⟨fun _ ↦ Subsingleton.elim _ _⟩
    exact mapPairFaithful _ _
  have hobj : ∀ (s : I) (z : Join K (Fin (m + 1))) l, (ψ s).obj z = .right l →
      ∃ j, z = .right j ∧ l = s.1.orderEmbOfFin s.2 j := fun s z l e ↦ by
    rcases z with a | j
    · cases e
    · exact ⟨j, rfl, (Join.right.inj e).symm⟩
  have hG : ∀ s : I, ∃ G : nerve (Join K (Fin (m + 1))) ⟶ X,
      (T.preimage (nerveMap (ψ s))).ι ≫ G =
        Subcomplex.lift ((T.preimage (nerveMap (ψ s))).ι ≫ nerveMap (ψ s))
          (by rintro d _ ⟨x, rfl⟩; exact x.2) ≫ h ∧ G ≫ q = nerveMap (ψ s) ≫ w := fun s ↦ by
    refine exists_extension_join (P := P) (n := m) (T.preimage (nerveMap (ψ s)))
      (fun d y hy ↦ hP d _ (fun i ↦ ?_) ?_)
      (fun d x hx ↦ hsmall ∅ (Nat.zero_le m) d fun i l e ↦ ?_) (fun k x hx0 hx ↦ ?_) _
      (nerveMap (ψ s) ≫ w) (by rw [Category.assoc, hhw]; rfl) f₁ (fun d x hx ↦ ?_) hw
    · change InPart P ((ψ s).obj ((y : ComposableArrows _ _).obj i))
      have := hy i
      rcases ey : (y : ComposableArrows _ _).obj i with a | j
      · rw [ey] at this; exact this
      · trivial
    · obtain ⟨l, hl⟩ : ∃ l, l ∉ s.1 := by
        by_contra hall
        have := Finset.eq_univ_of_forall fun l ↦ by_contra fun e ↦ hall ⟨l, e⟩
        have hc := s.2
        rw [this, Finset.card_univ, Fintype.card_fin] at hc
        omega
      refine ⟨l, fun i e ↦ hl ?_⟩
      obtain ⟨j, -, rfl⟩ := hobj s _ l e
      exact s.1.orderEmbOfFin_mem s.2 j
    · obtain ⟨j, hj, rfl⟩ := hobj s _ l e
      exact absurd (hx i j hj) id
    · obtain ⟨t, hxt, htle⟩ := hclosed k (x ⋙ ψ s) (fun e ↦ hx0 (by
        change InPart P ((ψ s).obj (x.obj 0)) at e
        rcases ex : x.obj 0 with a | j
        · rw [ex] at e; exact e
        · trivial)) hx
      refine (range_cone_le_onRight x hx0
        (s := {j | s.1.orderEmbOfFin s.2 j ∈ t}) fun i j e ↦
          hxt i _ (congrArg (ψ s).obj e)).trans fun d z hz ↦ htle d fun i l e ↦ ?_
      obtain ⟨j, hj, rfl⟩ := hobj s _ l e
      exact hz i j hj
    · let x' : ComposableArrows K d.unop.len := x
      have hx' : x' ⋙ Join.inclLeft K (Fin (n + 1)) ∈ T.obj d :=
        hsmall ∅ (Nat.zero_le m) d fun i l e ↦ by cases e
      refine Eq.trans (congrArg (h.app d) (show _ = (⟨_, hx'⟩ : (T : SSet.{max u v}).obj d) from
        Subtype.ext ?_)) (hf₁ d x hx')
      exact congrArg (fun G ↦ x' ⋙ G)
        (inclLeft_comp_mapPair (𝟭 K) (s.1.orderEmbOfFin s.2).monotone.functor)
  choose G hGR hGw using hG
  obtain ⟨g, hgA, -, hgw⟩ := exists_glue_family T (fun s : I ↦ nerveMap (ψ s)) h G q w hhw hGw
    (fun s d x hx ↦ congrArg (fun ψ ↦ ψ.app d ⟨x, hx⟩) (hGR s))
    (fun s s' d x x' hx e ↦ by
      obtain rfl : s = s' := by
        by_contra hne
        refine hx (hsmall (s.1 ∩ s'.1) ?_ d fun i l hl ↦ ?_)
        · have : s.1 ∩ s'.1 ⊂ s.1 := by
            refine Finset.inter_subset_left.ssubset_of_ne fun he ↦ hne (Subtype.ext ?_)
            exact Finset.eq_of_subset_of_card_le (Finset.inter_eq_left.1 he)
              (by rw [s.2, s'.2])
          have := Finset.card_lt_card this
          have := s.2
          omega
        · obtain ⟨j, -, rfl⟩ := hobj s _ l hl
          rw [e] at hl
          obtain ⟨j', -, hj'⟩ := hobj s' _ _ hl
          exact Finset.mem_inter.2
            ⟨s.1.orderEmbOfFin_mem s.2 j, hj' ▸ s'.1.orderEmbOfFin_mem s'.2 j'⟩
      have := hψfaith s
      obtain rfl : x = x' := comp_cancel (Φ := ψ s) (mapPair_obj_injective _ _ (fun _ _ h ↦ h)
        (s.1.orderEmbOfFin s.2).injective) e
      rfl)
  have hle : T' ≤ T ⊔ ⨆ s : I, Subcomplex.range (nerveMap (ψ s)) := by
    refine hT'.trans (sup_le_sup le_rfl (iSup_mono fun s d x hx ↦ ?_))
    have := hψfull s
    have := hψfaith s
    refine exists_comp_eq (ψ s) (x : ComposableArrows _ _) fun i ↦ ?_
    rcases e : (x : ComposableArrows _ _).obj i with a | l
    · exact ⟨.left a, rfl⟩
    · have hl : l ∈ Set.range (s.1.orderEmbOfFin s.2) := by
        rw [Finset.range_orderEmbOfFin]
        exact hx i l e
      obtain ⟨j, hj⟩ := hl
      exact ⟨.right j, congrArg Join.right hj⟩
  exact ⟨Subcomplex.homOfLE hle ≫ g, by rw [Category.assoc, hgw]; rfl, by rw [← hgA]; rfl⟩

/-- The restriction of a left Kan extended colimit cone is a colimit cone, over a
quasicategory. -/
theorem isColimitOver_restriction [InnerFibration q] [Quasicategory S]
    (hw : ∀ w, ¬ P w → NerveCone.IsColimitOver q
      (nerveMap (cone P (ComposableArrows.mk₀ w)) ≫ nerveMap (Join.inclLeft K (Fin 1)) ≫ F))
    (hF : NerveCone.IsColimitOver q F) :
    NerveCone.IsColimitOver q (nerveMap (part 0 P) ≫ F) := by
  intro r f0 w0 hfw0 hf0
  let φ := nerveMap (part (r + 1) P)
  let rim0 := NerveCone.rim (ObjectProperty.FullSubcategory P) (r + 1)
  obtain ⟨w, hwc, hw0⟩ := JoinFilling.exists_base_extension (n := r + 1) (P := P) (F ≫ q) w0 (by
    rw [← Category.assoc, ← hf0, Category.assoc, hfw0, ← Category.assoc]
    rfl)
  let A : (nerve (Join K (Fin (r + 2)))).Subcomplex := onRight K {0}
  have hcollapse : ∀ d (x : (nerve (Join K (Fin (r + 2)))).obj d), x ∈ A.obj d →
      ((x : ComposableArrows _ _) ⋙ collapse K (r + 1)) ⋙ NerveCone.inclZero K (r + 1) =
        (x : ComposableArrows _ _) := fun d x hx ↦ comp_collapse_inclZero _ hx
  obtain ⟨h₀, hA, hB, hh₀⟩ := exists_glue_family A (fun _ : Unit ↦ rim0.ι ≫ φ)
    (A.ι ≫ nerveMap (collapse K (r + 1)) ≫ F) (fun _ ↦ f0) q w (by
      ext d ⟨x, hx⟩
      refine (congrArg (fun ψ ↦ ψ.app d ((x : ComposableArrows _ _) ⋙ collapse K (r + 1)))
        hwc).symm.trans ?_
      exact congrArg (w.app d) (hcollapse d x hx))
    (fun _ ↦ by rw [Category.assoc, hw0, hfw0])
    (fun _ d y hy ↦ by
      let y' : ComposableArrows _ d.unop.len := y.1
      have e : (y' ⋙ collapse _ (r + 1)) ⋙ NerveCone.inclZero _ (r + 1) = y' :=
        comp_collapse_inclZero y' fun i l hl ↦
          hy i l (JoinFilling.obj_eq_of_comp_part_eq hl)
      refine Eq.trans ?_ ((congrArg (fun ψ ↦ ψ.app d (y' ⋙ collapse _ (r + 1))) hf0).trans ?_)
      · exact congrArg (f0.app d) (Subtype.ext e.symm)
      · exact congrArg (fun G ↦ F.app d (y' ⋙ G))
          (mapPair_comp_collapse (n := r + 1) (ObjectProperty.ι P)).symm)
    (fun _ _ d y y' _ e ↦ by
      obtain rfl : y = y' := Subtype.ext (nerveMap_part_injective P d e)
      rfl)
  let T₀ := A ⊔ ⨆ _ : Unit, Subcomplex.range (rim0.ι ≫ φ)
  let few : ℕ → (nerve (Join K (Fin (r + 2)))).Subcomplex := fun m ↦
    ⨆ s : {s : Finset (Fin (r + 2)) // s.card ≤ m}, onRight K ↑s.1
  have hfew : ∀ {m} {d} (x : (nerve (Join K (Fin (r + 2)))).obj d), x ∈ (few m).obj d ↔
      ∃ s : Finset (Fin (r + 2)), s.card ≤ m ∧ x ∈ (onRight K (↑s : Set (Fin (r + 2)))).obj d :=
    fun x ↦ by simp [few, Subfunctor.iSup_obj]
  have key : ∀ m ≤ r + 1, ∃ h : ((T₀ ⊔ few m : (nerve (Join K (Fin (r + 2)))).Subcomplex) :
      SSet.{max u v}) ⟶ X,
      h ≫ q = (T₀ ⊔ few m).ι ≫ w ∧ Subcomplex.homOfLE le_sup_left ≫ h = h₀ := by
    intro m hm
    induction m with
    | zero =>
      have hle : T₀ ⊔ few 0 ≤ T₀ := sup_le le_rfl fun d x hx ↦ by
        obtain ⟨s, hs, hx⟩ := (hfew x).1 hx
        obtain rfl := Finset.card_eq_zero.1 (Nat.le_zero.1 hs)
        exact Or.inl fun i l hl ↦ absurd (hx i l hl) (by simp)
      exact ⟨Subcomplex.homOfLE hle ≫ h₀, by rw [Category.assoc, hh₀]; rfl, rfl⟩
    | succ m ih =>
      obtain ⟨h, hhw, hh⟩ := ih (by omega)
      have hsmall : ∀ t : Finset (Fin (r + 2)), t.card ≤ m → onRight K ↑t ≤ T₀ ⊔ few m :=
        fun t ht d x hx ↦ Or.inr ((hfew x).2 ⟨t, ht, hx⟩)
      obtain ⟨h', hh'w, hh'⟩ := exists_onRight_step (P := P) hm (T₀ ⊔ few m) (fun d y hy hl ↦ by
          obtain ⟨z, rfl⟩ := exists_comp_part_eq (y : ComposableArrows _ _) hy
          obtain ⟨l, hl⟩ := hl
          refine Or.inl (Or.inr ((le_iSup (fun _ : Unit ↦ Subcomplex.range (rim0.ι ≫ φ)) ()) d
            ⟨⟨z, l, fun i e ↦ hl i (JoinFilling.obj_eq_of_comp_part_eq e)⟩, rfl⟩)))
        hsmall (fun k x hx0 hx ↦ by
          rcases hx with (hx | hx) | hx
          · exact ⟨{0}, fun i l e ↦ by simpa using (hx : _ ∈ A.obj (op ⦋k⦌)) i l e,
              fun d z hz ↦ Or.inl (Or.inl fun i l e ↦ by simpa using hz i l e)⟩
          · rw [iSup_const] at hx
            obtain ⟨y, rfl⟩ := hx
            refine absurd ?_ hx0
            change InPart P ((part (r + 1) P).obj ((y.1 : ComposableArrows _ k).obj 0))
            rcases (y.1 : ComposableArrows _ k).obj 0 with b | b
            exacts [b.property, trivial]
          · obtain ⟨t, ht, hx⟩ := (hfew _).1 hx
            exact ⟨t, hx, hsmall t ht⟩)
        h w hhw (nerveMap (Join.inclLeft K (Fin 1)) ≫ F) (fun d x hx ↦ by
          let x' : ComposableArrows K d.unop.len := x
          have hx' : x' ⋙ Join.inclLeft K (Fin (r + 2)) ∈ A.obj d := fun i l e ↦ by cases e
          refine (congrArg (fun ψ ↦ ψ.app d ⟨_, Or.inl hx'⟩) hh).trans
            ((congrArg (fun ψ ↦ ψ.app d ⟨_, hx'⟩) hA).trans ?_)
          exact congrArg (fun G ↦ F.app d (x' ⋙ G)) (inclLeft_comp_mapPair (𝟭 K)
            ((Functor.const (Fin (r + 2))).obj (0 : Fin 1))))
        hw (T₀ ⊔ few (m + 1)) (sup_le (le_sup_left.trans le_sup_left) fun d x hx ↦ by
          obtain ⟨t, ht, hxt⟩ := (hfew x).1 hx
          rcases ht.lt_or_eq with ht | ht
          · exact Or.inl (hsmall t (by omega) d hxt)
          · exact Or.inr ((le_iSup (fun s : {s : Finset (Fin (r + 2)) // s.card = m + 1} ↦
              onRight K (↑s.1 : Set (Fin (r + 2)))) ⟨t, ht⟩) d hxt))
        (sup_le_sup le_rfl fun d x hx ↦ by
          obtain ⟨t, ht, hxt⟩ := (hfew x).1 hx
          exact (hfew x).2 ⟨t, by omega, hxt⟩)
      exact ⟨h', hh'w, by rw [← hh, ← hh']; rfl⟩
  obtain ⟨h, hhw, hh⟩ := key (r + 1) le_rfl
  have hrim : NerveCone.rim K (r + 1) ≤ T₀ ⊔ few (r + 1) := fun d x hx ↦ by
    obtain ⟨l, hl⟩ := (mem_rim_iff x).1 hx
    exact Or.inr ((hfew x).2 ⟨Finset.univ.erase l, by simp,
      fun i j e ↦ Finset.mem_erase.2 ⟨hl i j e, Finset.mem_univ j⟩⟩)
  obtain ⟨G, hG, hGw⟩ := hF r (Subcomplex.homOfLE hrim ≫ h) w
    (by rw [Category.assoc, hhw]; rfl) (by
      ext d x
      let x' : ComposableArrows (Join K (Fin 1)) d.unop.len := x
      have hx : x' ⋙ NerveCone.inclZero K (r + 1) ∈ A.obj d := fun i l e ↦ by
        change (NerveCone.inclZero K (r + 1)).obj (x'.obj i) = _ at e
        rcases ex : x'.obj i with a | j <;> rw [ex] at e
        · cases e
        · exact (Join.right.inj e).symm
      refine (congrArg (fun ψ ↦ ψ.app d ⟨_, Or.inl hx⟩) hh).trans
        ((congrArg (fun ψ ↦ ψ.app d ⟨_, hx⟩) hA).trans ?_)
      exact congrArg (fun G ↦ F.app d (x' ⋙ G)) inclZero_comp_collapse)
  refine ⟨φ ≫ G, ?_, by rw [Category.assoc, hGw, hw0]⟩
  ext d ⟨y, hy⟩
  have hy' : φ.app d y ∈ (NerveCone.rim K (r + 1)).obj d := by
    obtain ⟨l, hl⟩ := hy
    exact ⟨l, fun i e ↦ hl i (part_obj_injective P (a₂ := Join.right l) e)⟩
  have hy₀ : φ.app d y ∈ T₀.obj d :=
    Or.inr ((le_iSup (fun _ : Unit ↦ Subcomplex.range (rim0.ι ≫ φ)) ()) d ⟨⟨y, hy⟩, rfl⟩)
  exact ((congrArg (fun ψ ↦ ψ.app d ⟨_, hy'⟩) hG).trans
    (congrArg (fun ψ ↦ ψ.app d ⟨_, hy₀⟩) hh)).trans
      (congrArg (fun ψ ↦ ψ.app d ⟨y, hy⟩) (hB ()))

/-- Transitivity: a left Kan extended cone is a colimit cone exactly if its restriction is. -/
theorem isColimitOver_restriction_iff [InnerFibration q] [Quasicategory S]
    (hw : ∀ w, ¬ P w → NerveCone.IsColimitOver q
      (nerveMap (cone P (ComposableArrows.mk₀ w)) ≫ nerveMap (Join.inclLeft K (Fin 1)) ≫ F)) :
    NerveCone.IsColimitOver q (nerveMap (part 0 P) ≫ F) ↔ NerveCone.IsColimitOver q F :=
  ⟨isColimitOver_of_restriction F hw, isColimitOver_restriction F hw⟩

/-- A cone on the subcategory extends to a cone on `K` over a given base with given restriction
to `K`, if this has colimit cones outside `P`. -/
theorem exists_cone_extension [InnerFibration q] (f₁ : nerve K ⟶ X)
    (F₀ : nerve (Join (ObjectProperty.FullSubcategory P) (Fin 1)) ⟶ X)
    (w : nerve (Join K (Fin 1)) ⟶ S)
    (hf : nerveMap (Join.inclLeft (ObjectProperty.FullSubcategory P) (Fin 1)) ≫ F₀ =
      nerveMap (ObjectProperty.ι P) ≫ f₁)
    (hf₁ : f₁ ≫ q = nerveMap (Join.inclLeft K (Fin 1)) ≫ w)
    (hF₀ : F₀ ≫ q = nerveMap (part 0 P) ≫ w)
    (hw : ∀ b, ¬ P b →
      NerveCone.IsColimitOver q (nerveMap (cone P (ComposableArrows.mk₀ b)) ≫ f₁)) :
    ∃ F : nerve (Join K (Fin 1)) ⟶ X, nerveMap (Join.inclLeft K (Fin 1)) ≫ F = f₁ ∧
      nerveMap (part 0 P) ≫ F = F₀ ∧ F ≫ q = w ∧
        (NerveCone.IsColimitOver q F₀ → NerveCone.IsColimitOver q F) := by
  obtain ⟨g₀, -, hg₀, hg₀w⟩ := exists_glue_family (⊥ : (nerve (Join K (Fin 1))).Subcomplex)
    (fun _ : Unit ↦ nerveMap (Join.inclLeft K (Fin 1)))
    ({ app := fun d ↦ ↾fun x ↦ (x.2 : False).elim
       naturality := fun d d' _ ↦ ConcreteCategory.hom_ext _ _ fun x ↦ (x.2 : False).elim } :
      ((⊥ : (nerve (Join K (Fin 1))).Subcomplex) : SSet.{max u v}) ⟶ X)
    (fun _ ↦ f₁) q w (by ext d x; exact (x.2 : False).elim) (fun _ ↦ hf₁)
    (fun _ d x hx ↦ (hx : False).elim)
    (fun _ _ d x x' _ e ↦ by
      obtain rfl : x = x' := comp_cancel (Φ := Join.inclLeft K (Fin 1))
        (fun a b h ↦ Join.left.inj h) e
      rfl)
  obtain ⟨g, hgA, hgB, hgw⟩ := exists_glue_family _ (fun _ : Unit ↦ nerveMap (part 0 P)) g₀
    (fun _ ↦ F₀) q w hg₀w (fun _ ↦ hF₀)
    (fun _ d y hy ↦ by
      rcases hy with hy | hy
      · exact (hy : False).elim
      rw [iSup_const] at hy
      obtain ⟨x, hx⟩ := hy
      let y' : ComposableArrows _ d.unop.len := y
      obtain ⟨z, hz⟩ := exists_comp_eq (Join.inclLeft _ (Fin 1)) y' fun i ↦ by
        rcases e : y'.obj i with a | l
        · exact ⟨a, rfl⟩
        · have e' : (x : ComposableArrows K _) ⋙ Join.inclLeft K (Fin 1) = y' ⋙ part 0 P := hx
          have := congrArg (fun z : ComposableArrows _ _ ↦ z.obj i) e'
          change Join.left _ = (part 0 P).obj (y'.obj i) at this
          rw [e] at this
          cases this
      subst hz
      refine (congrArg (fun ψ ↦ ψ.app d z) hf).trans ?_
      obtain rfl : (x : ComposableArrows K _) = z ⋙ ObjectProperty.ι P := by
        refine comp_cancel (Φ := Join.inclLeft K (Fin 1)) (fun a b h ↦ Join.left.inj h) ?_
        refine Eq.trans hx ?_
        change (z ⋙ Join.inclLeft _ (Fin 1)) ⋙ part 0 P =
          (z ⋙ ObjectProperty.ι P) ⋙ Join.inclLeft K (Fin 1)
        rw [Functor.assoc z, Functor.assoc z, inclLeft_comp_mapPair]
      refine ((congrArg (fun ψ ↦ ψ.app d (z ⋙ ObjectProperty.ι P)) (hg₀ ())).symm.trans ?_)
      exact congrArg (g₀.app d) (Subtype.ext hx))
    (fun _ _ d y y' _ e ↦ by obtain rfl := nerveMap_part_injective P d e; rfl)
  have hleft : onRight K ∅ ≤ ⨆ _ : Unit, Subcomplex.range
      (nerveMap (Join.inclLeft K (Fin 1))) := fun d x hx ↦ by
    rw [iSup_const]
    refine exists_comp_eq (Join.inclLeft K (Fin 1)) (x : ComposableArrows _ _) fun i ↦ ?_
    rcases e : (x : ComposableArrows _ _).obj i with a | l
    · exact ⟨a, rfl⟩
    · exact absurd (hx i l e) id
  obtain ⟨F, hF, hFw⟩ := exists_extension_join (P := P) _
    (range_nerveMap_part.symm.le.trans
      (le_trans (le_iSup (fun _ : Unit ↦ Subcomplex.range (nerveMap (part 0 P))) ())
        le_sup_right))
    (hleft.trans (le_sup_right.trans le_sup_left))
    (fun m x hx0 hx ↦ by
      rcases hx with (hx | hx) | hx
      · exact (hx : False).elim
      · rw [iSup_const] at hx
        obtain ⟨z, hz⟩ := hx
        refine (range_cone_le_onRight x hx0 (s := ∅) fun i l hl ↦ ?_).trans
          (hleft.trans (le_sup_right.trans le_sup_left))
        have e' : (z : ComposableArrows K m) ⋙ Join.inclLeft K (Fin 1) = x := hz
        rw [← e'] at hl
        cases hl
      · rw [iSup_const, range_nerveMap_part] at hx
        exact absurd (hx 0) hx0)
    g w hgw f₁ (fun d x _ ↦
      (congrArg (fun ψ ↦ ψ.app d ⟨_, Or.inr ((le_iSup (fun _ : Unit ↦
        Subcomplex.range (nerveMap (Join.inclLeft K (Fin 1)))) ()) d ⟨x, rfl⟩)⟩) hgA).trans
          (congrArg (fun ψ ↦ ψ.app d x) (hg₀ ()))) hw
  have hFl : nerveMap (Join.inclLeft K (Fin 1)) ≫ F = f₁ := by
    rw [← hg₀ (), ← hgA, ← hF]; rfl
  have hFp : nerveMap (part 0 P) ≫ F = F₀ := by rw [← hgB (), ← hF]; rfl
  refine ⟨F, hFl, hFp, hFw, fun h ↦ isColimitOver_of_restriction (P := P) F (fun b hb ↦ ?_) ?_⟩
  · rw [hFl]; exact hw b hb
  · rw [hFp]; exact h

end KanExtension

end InfinityCat
