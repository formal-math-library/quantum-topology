import Canon.Lemmas.InfinityCat.LinearTransform.EdgeFamilies
import Canon.Lemmas.InfinityCat.BaseChange
import Canon.Lemmas.InfinityCat.CoCartesianMarkedExtension
import Canon.Lemmas.InfinityCat.Straightening.Edges
import Canon.Lemmas.InfinityCat.Straightening.ExtensionAlong

/-!
# Spans of coCartesian edges over a family of spans

Let `p : X ⟶ S` be a map and `u, v : T ⟶ S^Δ[1]` two families of edges of `S` with the same
starts.  The spans over `(u, v)` are pairs of `p`-coCartesian edges over them with a common start.
For a coCartesian fibration `p` they form a trivial fibration over the families of starts, and
their map to the families of pairs of ends is an inner fibration that preserves coCartesian edges
over `T`.

## Main definitions

* `InfinityCat.edgeSpans p u v`, with `edgeSpans.left`, `edgeSpans.right`, `edgeSpans.base`, the
  map `edgeSpans.start` to the starts and `edgeSpans.toEnds` to the pairs of ends.

## Main results

* `InfinityCat.edgeSpans.rlp_start`: the spans are trivially fibred over their starts.
* `InfinityCat.edgeSpans.innerFibration_toEnds`
* `InfinityCat.edgeSpans.isCoCartesianEdge_toEnds`
* `InfinityCat.edgeSpans.isCoCartesianEdge_start_of_ends`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits

namespace InfinityCat

variable {X Y S R T : SSet.{u}}

/-! ### Products of two coCartesian fibrations -/

/-- An edge of a product of two simplicial sets is coCartesian if both components are. -/
theorem IsCoCartesianEdge.tensorHom {p : X ⟶ S} {q : Y ⟶ R} {e : (X ⊗ Y) _⦋1⦌}
    (h₁ : IsCoCartesianEdge p e.1) (h₂ : IsCoCartesianEdge q e.2) :
    IsCoCartesianEdge (p ⊗ₘ q) e := by
  intro n σ₀ τ hσ₀ he
  obtain ⟨σ, hσ, hσp⟩ := h₁ n (σ₀ ≫ fst _ _) (τ ≫ fst _ _)
    (by rw [← reassoc_of% hσ₀, Category.assoc, tensorHom_fst]) (congrArg Prod.fst he)
  obtain ⟨σ', hσ', hσq⟩ := h₂ n (σ₀ ≫ snd _ _) (τ ≫ snd _ _)
    (by rw [← reassoc_of% hσ₀, Category.assoc, tensorHom_snd]) (congrArg Prod.snd he)
  refine ⟨lift σ σ', ?_, ?_⟩
  · apply CartesianMonoidalCategory.hom_ext <;> simp [hσ, hσ']
  · apply CartesianMonoidalCategory.hom_ext <;> simp [hσp, hσq]

/-- A product of two coCartesian fibrations is a coCartesian fibration. -/
theorem IsCoCartesianFibration.tensorHom {p : X ⟶ S} {q : Y ⟶ R}
    (hp : IsCoCartesianFibration p) (hq : IsCoCartesianFibration q) :
    IsCoCartesianFibration (p ⊗ₘ q) := by
  refine ⟨⟨fun A B i hi => ⟨fun {a b} sq => ?_⟩⟩, fun x f hf => ?_⟩
  · have := hp.1.mem i hi
    have := hq.1.mem i hi
    have sq₁ : CommSq (a ≫ fst X Y) i p (b ≫ fst S R) :=
      ⟨by rw [← reassoc_of% sq.w, Category.assoc, tensorHom_fst]⟩
    have sq₂ : CommSq (a ≫ snd X Y) i q (b ≫ snd S R) :=
      ⟨by rw [← reassoc_of% sq.w, Category.assoc, tensorHom_snd]⟩
    exact ⟨⟨⟨lift sq₁.lift sq₂.lift,
      by apply CartesianMonoidalCategory.hom_ext <;> simp,
      by apply CartesianMonoidalCategory.hom_ext <;> simp⟩⟩⟩
  · obtain ⟨e, he₁, he₂, he₃⟩ := hp.2 x.1 f.1 (congrArg Prod.fst hf)
    obtain ⟨e', he₁', he₂', he₃'⟩ := hq.2 x.2 f.2 (congrArg Prod.snd hf)
    exact ⟨(e, e'), Prod.ext he₁ he₁', Prod.ext he₂ he₂', IsCoCartesianEdge.tensorHom he₃ he₃'⟩

/-! ### Spans -/

variable (p : X ⟶ S) (u v : T ⟶ (ihom (Δ[1] : SSet.{u})).obj S)

/-- The coCartesian edges over a family of edges, with their place in the family. -/
noncomputable abbrev edgesOver : SSet.{u} :=
  pullback ((coCartesianArrows p).ι ≫ (ihom (Δ[1] : SSet.{u})).map p) u

/-- The start of an edge over a family, and its place in the family. -/
noncomputable def edgesOver.start : edgesOver p u ⟶ X ⊗ T :=
  CartesianMonoidalCategory.lift
    (pullback.fst _ _ ≫ (coCartesianArrows p).ι ≫ arrowEnd X 0) (pullback.snd _ _)

/-- The spans of coCartesian edges over two families of edges with the same starts. -/
noncomputable abbrev edgeSpans : SSet.{u} :=
  pullback (edgesOver.start p u) (edgesOver.start p v)

/-- The pairs of ends of spans over two families of edges. -/
noncomputable abbrev spanEnds : SSet.{u} :=
  pullback (p ⊗ₘ p) (CartesianMonoidalCategory.lift (u ≫ arrowEnd S 1) (v ≫ arrowEnd S 1))

/-- For a family of coCartesian edges the ends of an edge of the parameters with coCartesian
start are joined by a coCartesian edge. -/
theorem isCoCartesianEdge_arrowEnd_one {X S Y : SSet.{u}} [Quasicategory S] {p : X ⟶ S}
    (hp : InnerFibration p) {g : Y ⟶ (ihom (Δ[1] : SSet.{u})).obj X}
    (hg : ∀ x, IsCoCartesianEdge p (ihomEdge (g.app _ x))) {e : Y _⦋1⦌}
    (h0 : IsCoCartesianEdge p ((arrowEnd X 0).app _ (g.app _ e))) :
    IsCoCartesianEdge p ((arrowEnd X 1).app _ (g.app _ e)) := by
  let ε := SSet.yonedaEquiv.symm e ≫ g
  have hε : ∀ i : Fin 2, SSet.yonedaEquiv (ε ≫ arrowEnd X i) =
      (MonoidalClosed.uncurry ε).app _ ((Δ[1] : SSet.{u}).σ 0 (stdSimplex.obj₀Equiv.symm i),
        stdSimplex.objEquiv.symm (𝟙 ⦋1⦌)) := fun i => by
    rw [← lift_const_uncurry, SSet.yonedaEquiv_comp]
    refine congrArg ((MonoidalClosed.uncurry ε).app _) (Prod.ext ?_ rfl)
    exact stdSimplex.ext _ _ fun k => rfl
  have h1 := isCoCartesianEdge_end_one hp (MonoidalClosed.uncurry ε)
    (stdSimplex.objEquiv.symm (𝟙 ⦋1⦌)) (fun i => by
      have := hg ((SSet.yonedaEquiv.symm e).app _
        ((Δ[1] : SSet.{u}).δ i (stdSimplex.objEquiv.symm (𝟙 ⦋1⦌))))
      rw [← NatTrans.comp_app_apply, ihomEdge_app, SSet.yonedaEquiv_comp,
        yonedaEquiv_lift_id_const] at this
      exact this)
    (by
      rw [← hε 0, SSet.yonedaEquiv_comp, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
      exact h0)
  rwa [← hε 1, SSet.yonedaEquiv_comp, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply] at h1

namespace edgeSpans

/-- The first edge of a span. -/
noncomputable def left : edgeSpans p u v ⟶ (ihom (Δ[1] : SSet.{u})).obj X :=
  pullback.fst _ _ ≫ pullback.fst _ _ ≫ (coCartesianArrows p).ι

/-- The second edge of a span. -/
noncomputable def right : edgeSpans p u v ⟶ (ihom (Δ[1] : SSet.{u})).obj X :=
  pullback.snd _ _ ≫ pullback.fst _ _ ≫ (coCartesianArrows p).ι

/-- The place of a span in the family. -/
noncomputable def base : edgeSpans p u v ⟶ T :=
  pullback.fst _ _ ≫ pullback.snd _ _

/-- The two edges of a span lie over the two families. -/
@[reassoc]
theorem left_map : left p u v ≫ (ihom (Δ[1] : SSet.{u})).map p = base p u v ≫ u := by
  rw [left, base, Category.assoc, Category.assoc, Category.assoc]
  exact congrArg (pullback.fst _ _ ≫ ·) pullback.condition

/-- The second edge of a span has the place of the first. -/
theorem snd_base : pullback.snd _ _ ≫ pullback.snd _ _ = base p u v := by
  have h := congrArg (· ≫ snd _ _)
    (pullback.condition (f := edgesOver.start p u) (g := edgesOver.start p v))
  simp only [edgesOver.start, Category.assoc, lift_snd] at h
  exact h.symm

/-- The second edge of a span lies over the second family. -/
@[reassoc]
theorem right_map : right p u v ≫ (ihom (Δ[1] : SSet.{u})).map p = base p u v ≫ v := by
  rw [right, ← snd_base, Category.assoc, Category.assoc, Category.assoc]
  exact congrArg (pullback.snd _ _ ≫ ·) pullback.condition

/-- The two edges of a span have the same start. -/
@[reassoc]
theorem left_start : left p u v ≫ arrowEnd X 0 = right p u v ≫ arrowEnd X 0 := by
  have h := congrArg (· ≫ fst _ _)
    (pullback.condition (f := edgesOver.start p u) (g := edgesOver.start p v))
  simp only [Category.assoc] at h
  rw [left, right, Category.assoc, Category.assoc, Category.assoc, Category.assoc]
  exact ((congrArg (pullback.fst _ _ ≫ ·) (lift_fst _ _).symm).trans h).trans
    (congrArg (pullback.snd _ _ ≫ ·) (lift_fst _ _))

/-- The edges of a span are coCartesian. -/
theorem isCoCartesianEdge_left (x : (edgeSpans p u v) _⦋0⦌) :
    IsCoCartesianEdge p (ihomEdge ((left p u v).app _ x)) :=
  (vertex_mem_fullSubcomplex_iff _).1
    ((pullback.fst _ _ : edgesOver p u ⟶ _).app _
      ((pullback.fst _ _ : edgeSpans p u v ⟶ _).app _ x)).2

/-- The edges of a span are coCartesian. -/
theorem isCoCartesianEdge_right (x : (edgeSpans p u v) _⦋0⦌) :
    IsCoCartesianEdge p (ihomEdge ((right p u v).app _ x)) :=
  (vertex_mem_fullSubcomplex_iff _).1
    ((pullback.fst _ _ : edgesOver p v ⟶ _).app _
      ((pullback.snd _ _ : edgeSpans p u v ⟶ _).app _ x)).2

/-- A map into the spans is given by its two edges and its place in the family. -/
theorem exists_lift {K : SSet.{u}} (τ : K ⟶ T) (l r : K ⟶ (ihom (Δ[1] : SSet.{u})).obj X)
    (hl : l ≫ (ihom (Δ[1] : SSet.{u})).map p = τ ≫ u)
    (hr : r ≫ (ihom (Δ[1] : SSet.{u})).map p = τ ≫ v)
    (hlr : l ≫ arrowEnd X 0 = r ≫ arrowEnd X 0)
    (hlc : ∀ x : K _⦋0⦌, IsCoCartesianEdge p (ihomEdge (l.app _ x)))
    (hrc : ∀ x : K _⦋0⦌, IsCoCartesianEdge p (ihomEdge (r.app _ x))) :
    ∃ σ : K ⟶ edgeSpans p u v,
      σ ≫ left p u v = l ∧ σ ≫ right p u v = r ∧ σ ≫ base p u v = τ := by
  have hle : Subcomplex.range l ≤ coCartesianArrows p := range_le_fullSubcomplex l hlc
  have hre : Subcomplex.range r ≤ coCartesianArrows p := range_le_fullSubcomplex r hrc
  let l' : K ⟶ edgesOver p u := pullback.lift (Subcomplex.lift l hle) τ
    (by rw [← Category.assoc, Subcomplex.lift_ι, hl])
  let r' : K ⟶ edgesOver p v := pullback.lift (Subcomplex.lift r hre) τ
    (by rw [← Category.assoc, Subcomplex.lift_ι, hr])
  have hl' : l' ≫ pullback.fst _ _ ≫ (coCartesianArrows p).ι = l := by
    rw [pullback.lift_fst_assoc, Subcomplex.lift_ι]
  have hr' : r' ≫ pullback.fst _ _ ≫ (coCartesianArrows p).ι = r := by
    rw [pullback.lift_fst_assoc, Subcomplex.lift_ι]
  have hw : l' ≫ edgesOver.start p u = r' ≫ edgesOver.start p v := by
    apply CartesianMonoidalCategory.hom_ext
    · simp only [edgesOver.start, Category.assoc, lift_fst]
      rw [reassoc_of% hl', reassoc_of% hr', hlr]
    · simp only [edgesOver.start, Category.assoc, lift_snd]
      rw [pullback.lift_snd, pullback.lift_snd]
  refine ⟨pullback.lift l' r' hw, ?_, ?_, ?_⟩
  · rw [left, pullback.lift_fst_assoc, hl']
  · rw [right, pullback.lift_snd_assoc, hr']
  · rw [base, pullback.lift_fst_assoc, pullback.lift_snd]

/-- Two maps into the spans with the same edges and places agree. -/
theorem hom_ext {K : SSet.{u}} {σ σ' : K ⟶ edgeSpans p u v}
    (hl : σ ≫ left p u v = σ' ≫ left p u v) (hr : σ ≫ right p u v = σ' ≫ right p u v)
    (hb : σ ≫ base p u v = σ' ≫ base p u v) : σ = σ' := by
  refine pullback.hom_ext (pullback.hom_ext ?_ ?_) (pullback.hom_ext ?_ ?_)
  · rw [← cancel_mono (coCartesianArrows p).ι]
    simpa only [left, Category.assoc] using hl
  · simpa only [base, Category.assoc] using hb
  · rw [← cancel_mono (coCartesianArrows p).ι]
    simpa only [right, Category.assoc] using hr
  · rw [Category.assoc, Category.assoc, snd_base]
    exact hb

/-- The start of a span, in the family of starts. -/
noncomputable def start : edgeSpans p u v ⟶ pullback p (u ≫ arrowEnd S 0) :=
  pullback.lift (left p u v ≫ arrowEnd X 0) (base p u v)
    (by rw [Category.assoc, ← map_arrowEnd, left_map_assoc])

/-- The start of a span in the simplicial set. -/
@[reassoc]
theorem start_fst : start p u v ≫ pullback.fst _ _ = left p u v ≫ arrowEnd X 0 :=
  pullback.lift_fst _ _ _

/-- The start keeps the place. -/
@[reassoc]
theorem start_snd : start p u v ≫ pullback.snd _ _ = base p u v :=
  pullback.lift_snd _ _ _

/-- The ends of a span. -/
noncomputable def toEnds : edgeSpans p u v ⟶ spanEnds p u v :=
  pullback.lift
    (CartesianMonoidalCategory.lift (left p u v ≫ arrowEnd X 1) (right p u v ≫ arrowEnd X 1))
    (base p u v) (by
      rw [lift_map, comp_lift, Category.assoc, Category.assoc, ← map_arrowEnd, left_map_assoc,
        right_map_assoc])

/-- The ends keep the place. -/
@[reassoc]
theorem toEnds_base : toEnds p u v ≫ pullback.snd _ _ = base p u v :=
  pullback.lift_snd _ _ _

/-- The first end of a span. -/
@[reassoc]
theorem toEnds_left : toEnds p u v ≫ pullback.fst _ _ ≫ fst X X = left p u v ≫ arrowEnd X 1 := by
  rw [toEnds, pullback.lift_fst_assoc, lift_fst]

/-- The second end of a span. -/
@[reassoc]
theorem toEnds_right :
    toEnds p u v ≫ pullback.fst _ _ ≫ snd X X = right p u v ≫ arrowEnd X 1 := by
  rw [toEnds, pullback.lift_fst_assoc, lift_snd]

variable {p u v} (h : u ≫ arrowEnd S 0 = v ≫ arrowEnd S 0)
include h

/-- **Spans are trivially fibred over their starts.** -/
theorem rlp_start (hp : IsCoCartesianFibration p) :
    (MorphismProperty.monomorphisms SSet.{u}).rlp (start p u v) := by
  intro A K i hi
  have : Mono i := hi
  refine ⟨fun {a b} sq => ?_⟩
  have hw₀ := congrArg (· ≫ pullback.fst _ _) sq.w
  have hw₁ := congrArg (· ≫ pullback.snd _ _) sq.w
  simp only [start, Category.assoc, pullback.lift_fst, pullback.lift_snd] at hw₀ hw₁
  have hs : (b ≫ pullback.fst _ _) ≫ p = (b ≫ pullback.snd _ _) ≫ u ≫ arrowEnd S 0 := by
    rw [Category.assoc, pullback.condition, Category.assoc]
  obtain ⟨l, hl, hlp, hls, hlc⟩ := hp.exists_edges i ((b ≫ pullback.snd _ _) ≫ u)
    (b ≫ pullback.fst _ _) (a ≫ left p u v) (by rw [hs, Category.assoc (b ≫ _)])
    (by rw [Category.assoc, left_map, reassoc_of% hw₁]; simp only [Category.assoc])
    (by rw [Category.assoc, hw₀])
    (fun x => isCoCartesianEdge_left p u v (a.app _ x))
  obtain ⟨r, hr, hrp, hrs, hrc⟩ := hp.exists_edges i ((b ≫ pullback.snd _ _) ≫ v)
    (b ≫ pullback.fst _ _) (a ≫ right p u v)
    ((hs.trans (congrArg ((b ≫ pullback.snd _ _) ≫ ·) h)).trans (Category.assoc _ _ _).symm)
    (by rw [Category.assoc, right_map, reassoc_of% hw₁]; simp only [Category.assoc])
    (by rw [Category.assoc, ← left_start, hw₀])
    (fun x => isCoCartesianEdge_right p u v (a.app _ x))
  obtain ⟨σ, hσl, hσr, hσb⟩ := exists_lift p u v (b ≫ pullback.snd _ _) l r hlp hrp
    (hls.trans hrs.symm) hlc hrc
  refine ⟨⟨⟨σ, hom_ext p u v ?_ ?_ ?_, pullback.hom_ext ?_ ?_⟩⟩⟩
  · rw [Category.assoc, hσl, hl]
  · rw [Category.assoc, hσr, hr]
  · rw [Category.assoc, hσb, hw₁]
  · rw [start, Category.assoc, pullback.lift_fst, reassoc_of% hσl, hls]
  · rw [start, Category.assoc, pullback.lift_snd, hσb]

/-- The spans form a coCartesian fibration over the family. -/
theorem isCoCartesianFibration_base (hp : IsCoCartesianFibration p) :
    IsCoCartesianFibration (base p u v) := by
  rw [← pullback.lift_snd (left p u v ≫ arrowEnd X 0) (base p u v)
    (by rw [Category.assoc, ← map_arrowEnd, left_map_assoc])]
  exact Straightening.isCoCartesianFibration_comp_of_rlp (rlp_start h hp)
    (IsCoCartesianFibration.of_isPullback (IsPullback.of_hasPullback _ _) hp)

/-- The map to the ends is an inner fibration. -/
theorem innerFibration_toEnds (hp : IsCoCartesianFibration p) :
    InnerFibration (toEnds p u v) := by
  have := hp.1
  refine ⟨fun A₀ B₀ f₀ hf₀ => ?_⟩
  obtain ⟨i, h0, hn⟩ := hf₀
  refine ⟨fun {a b} sq => ?_⟩
  let A := (Λ[_, i] : (Δ[_] : SSet.{u}).Subcomplex)
  let τ := b ≫ pullback.snd _ _
  have hw₁ : a ≫ base p u v = A.ι ≫ τ := by
    rw [← toEnds_base, reassoc_of% sq.w]
  have hwl : (a ≫ left p u v) ≫ arrowEnd _ 1 = A.ι ≫ b ≫ pullback.fst _ _ ≫ fst _ _ := by
    rw [Category.assoc, ← toEnds_left, reassoc_of% sq.w]
  have hwr : (a ≫ right p u v) ≫ arrowEnd _ 1 = A.ι ≫ b ≫ pullback.fst _ _ ≫ snd _ _ := by
    rw [Category.assoc, ← toEnds_right, reassoc_of% sq.w]
  obtain ⟨s, hs, hsp⟩ := exists_inner_horn_lift p h0 hn (a ≫ left p u v ≫ arrowEnd _ 0)
    (τ ≫ u ≫ arrowEnd _ 0) (by
      simp only [Category.assoc]
      rw [← map_arrowEnd, left_map_assoc, reassoc_of% hw₁])
  have hb := pullback.condition (f := p ⊗ₘ p)
    (g := CartesianMonoidalCategory.lift (u ≫ arrowEnd _ 1) (v ≫ arrowEnd _ 1))
  obtain ⟨l, hl, hlp, hl₀, hl₁⟩ := exists_edges_of_innerAnodyne (p := p) A
    (innerAnodyneExtensions.horn_ι h0 hn) (τ ≫ u) s (b ≫ pullback.fst _ _ ≫ fst _ _)
    (a ≫ left p u v) (by rw [hsp]; simp only [τ, Category.assoc])
    (by simp only [τ, Category.assoc]; rw [← tensorHom_fst p p, reassoc_of% hb, lift_fst])
    (by rw [Category.assoc, left_map, reassoc_of% hw₁]) (by rw [hs, Category.assoc]) hwl
  obtain ⟨r, hr, hrp, hr₀, hr₁⟩ := exists_edges_of_innerAnodyne (p := p) A
    (innerAnodyneExtensions.horn_ι h0 hn) (τ ≫ v) s (b ≫ pullback.fst _ _ ≫ snd _ _)
    (a ≫ right p u v) (by rw [hsp, h]; simp only [τ, Category.assoc])
    (by simp only [τ, Category.assoc]; rw [← tensorHom_snd p p, reassoc_of% hb, lift_snd])
    (by rw [Category.assoc, right_map, reassoc_of% hw₁])
    (by rw [hs, Category.assoc, left_start]) hwr
  have hvert : ∀ x, ∃ y : (A : SSet.{u}) _⦋0⦌, y.1 = x := fun x =>
    ⟨⟨x, by simp [A, horn_obj_zero]⟩, rfl⟩
  obtain ⟨σ, hσl, hσr, hσb⟩ := exists_lift p u v τ l r hlp hrp (hl₀.trans hr₀.symm)
    (fun x => by
      obtain ⟨y, rfl⟩ := hvert x
      rw [show l.app _ y.1 = (left p u v).app _ (a.app _ y) from
        ConcreteCategory.congr_hom (NatTrans.congr_app hl _) y]
      exact isCoCartesianEdge_left p u v _)
    (fun x => by
      obtain ⟨y, rfl⟩ := hvert x
      rw [show r.app _ y.1 = (right p u v).app _ (a.app _ y) from
        ConcreteCategory.congr_hom (NatTrans.congr_app hr _) y]
      exact isCoCartesianEdge_right p u v _)
  refine ⟨⟨⟨σ, hom_ext p u v ?_ ?_ ?_, pullback.hom_ext ?_ ?_⟩⟩⟩
  · rw [Category.assoc, hσl, hl]
  · rw [Category.assoc, hσr, hr]
  · rw [Category.assoc, hσb, hw₁]
  · apply CartesianMonoidalCategory.hom_ext
    · simp only [Category.assoc, toEnds_left]
      rw [reassoc_of% hσl, hl₁]
    · simp only [Category.assoc, toEnds_right]
      rw [reassoc_of% hσr, hr₁]
  · rw [Category.assoc, toEnds_base, hσb]

/-- The map to the ends preserves coCartesian edges over the family. -/
theorem isCoCartesianEdge_toEnds [Quasicategory S] (hp : IsCoCartesianFibration p)
    {e : (edgeSpans p u v) _⦋1⦌} (he : IsCoCartesianEdge (base p u v) e) :
    IsCoCartesianEdge (pullback.snd _ _) ((toEnds p u v).app _ e) := by
  have hstart : IsCoCartesianEdge p ((arrowEnd X 0).app _ ((left p u v).app _ e)) := by
    rw [← pullback.lift_snd (left p u v ≫ arrowEnd X 0) (base p u v)
      (by rw [Category.assoc, ← map_arrowEnd, left_map_assoc])] at he
    have := (Straightening.isCoCartesianEdge_app_iff_of_isPullback hp
      (IsPullback.of_hasPullback p (u ≫ arrowEnd S 0)) _).2
      ((isCoCartesianEdge_comp_iff_of_rlp (rlp_start h hp) (pullback.snd _ _) e).1 he)
    rwa [← NatTrans.comp_app_apply, start, pullback.lift_fst] at this
  have hside := fun (g : edgeSpans p u v ⟶ (ihom (Δ[1] : SSet.{u})).obj X) hg =>
    isCoCartesianEdge_arrowEnd_one hp.1 (g := g) hg (e := e)
  refine IsCoCartesianEdge.of_isPullback (IsPullback.of_hasPullback _ _)
    (IsCoCartesianEdge.tensorHom ?_ ?_)
  · have := hside _ (isCoCartesianEdge_left p u v) hstart
    rwa [← NatTrans.comp_app_apply, ← toEnds_left, NatTrans.comp_app_apply,
      NatTrans.comp_app_apply] at this
  · have := hside _ (isCoCartesianEdge_right p u v)
      (by rwa [← NatTrans.comp_app_apply, ← left_start, NatTrans.comp_app_apply])
    rwa [← NatTrans.comp_app_apply, ← toEnds_right, NatTrans.comp_app_apply,
      NatTrans.comp_app_apply] at this

/-- When spans are trivially fibred over their ends, an edge of spans with coCartesian edges
between the ends joins the starts by a coCartesian edge. -/
theorem isCoCartesianEdge_start_of_ends (hp : IsCoCartesianFibration p)
    (hsp : (MorphismProperty.monomorphisms SSet.{u}).rlp (toEnds p u v))
    {e : (edgeSpans p u v) _⦋1⦌}
    (hl : IsCoCartesianEdge p ((left p u v ≫ arrowEnd X 1).app _ e))
    (hr : IsCoCartesianEdge p ((right p u v ≫ arrowEnd X 1).app _ e)) :
    IsCoCartesianEdge p ((left p u v ≫ arrowEnd X 0).app _ e) := by
  have he : IsCoCartesianEdge (toEnds p u v ≫ pullback.snd _ _) e :=
    (isCoCartesianEdge_comp_iff_of_rlp hsp _ e).2
      (IsCoCartesianEdge.of_isPullback (IsPullback.of_hasPullback _ _)
        (IsCoCartesianEdge.tensorHom
          (by rwa [← toEnds_left, NatTrans.comp_app_apply, NatTrans.comp_app_apply] at hl)
          (by rwa [← toEnds_right, NatTrans.comp_app_apply, NatTrans.comp_app_apply] at hr)))
  rw [toEnds_base, ← pullback.lift_snd (left p u v ≫ arrowEnd X 0) (base p u v)
    (by rw [Category.assoc, ← map_arrowEnd, left_map_assoc])] at he
  have := (Straightening.isCoCartesianEdge_app_iff_of_isPullback hp
    (IsPullback.of_hasPullback p (u ≫ arrowEnd S 0)) _).2
    ((isCoCartesianEdge_comp_iff_of_rlp (rlp_start h hp) (pullback.snd _ _) e).1 he)
  rwa [← NatTrans.comp_app_apply, start, pullback.lift_fst] at this

end edgeSpans

end InfinityCat
