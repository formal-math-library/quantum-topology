/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheory.GraphHQFT.EmbeddingOfSystem
import Canon.Lemmas.HQFT.OrientationPreserving

/-!
# Identities, composites and inverses of embeddings

`G`-graphs and coloured `G`-graphs form a category with the embeddings as morphisms.  An embedding
that reaches all strata, along a diffeomorphism, has an inverse.

## Main definitions

* `FurtherTheory.GraphHQFT.MappedGraph.Embedding.refl`, `comp`, `symm`: the case of `G`-graphs.
* `FurtherTheory.GraphHQFT.ColouredMappedGraph.Embedding.pullFrame`: a system of tracks of a
  coloured graph gives one of each coloured graph inside it.
* `FurtherTheory.GraphHQFT.ColouredMappedGraph.Embedding.refl`, `comp`, `symm`: identities,
  composites and inverses.
-/

open Set CategoryTheory MonoidalCategory TensorCat
open scoped Manifold ContDiff

universe w w' v' v u

noncomputable section

namespace FurtherTheory.GraphHQFT

variable {X : Type v'} [TopologicalSpace X] {x : X}

namespace MappedGraph.Embedding

/-- The identity carries a `G`-graph into itself. -/
def refl (P : MappedGraph X x) : P.Embedding P id where
  isClosedEmbedding := .id
  contMDiff := contMDiff_id
  isPreserving := P.space.orientation.isPreserving_id
  arc := id
  coupon := id
  legs_eq _ _ := by simp
  arc_eq _ _ _ := rfl
  coupon_eq _ _ _ := rfl
  map_eq _ _ h := congrArg P.map (Subtype.ext h)

variable {P Q R : MappedGraph X x} {j : P.space.W → Q.space.W} {j' : Q.space.W → R.space.W}

theorem mem_support (F : P.Embedding Q j) {w : P.space.W} (hw : w ∈ P.graph.support) :
    j w ∈ Q.graph.support := by
  rcases hw with h | h <;> simp only [mem_iUnion, mem_image] at h
  · obtain ⟨c, p, hp, rfl⟩ := h
    refine .inl (mem_iUnion.2 ⟨F.coupon c, p, hp, F.coupon_eq c p ⟨hp.1, hp.2.1, ?_⟩⟩)
    rw [hp.2.2]
    norm_num
  · obtain ⟨r, p, hp, rfl⟩ := h
    refine .inr (mem_iUnion.2 ⟨F.arc r, p, hp, F.arc_eq r p ⟨?_, hp.2.1, ?_⟩⟩)
    · rw [hp.1]
      norm_num
    · rw [hp.2.2]
      norm_num

/-- Embeddings are composed. -/
def comp (F : P.Embedding Q j) (F' : Q.Embedding R j') : P.Embedding R (j' ∘ j) where
  isClosedEmbedding := F'.isClosedEmbedding.comp F.isClosedEmbedding
  contMDiff := F'.contMDiff.comp F.contMDiff
  isPreserving := F'.isPreserving.comp F.isPreserving
    (fun _ => F'.contMDiff.mdifferentiableAt (by simp))
    fun _ => F.contMDiff.mdifferentiableAt (by simp)
  arc := F'.arc ∘ F.arc
  coupon := F'.coupon ∘ F.coupon
  legs_eq _ _ := by simp [F'.legs_eq, F.legs_eq]
  arc_eq _ _ hp := by simp [F'.arc_eq _ _ hp, F.arc_eq _ _ hp]
  coupon_eq _ _ hp := by simp [F'.coupon_eq _ _ hp, F.coupon_eq _ _ hp]
  map_eq w w' h := by
    have hw : j w ∈ Q.graph.supportᶜ := fun hw => w'.2 (h ▸ F'.mem_support hw)
    rw [F'.map_eq ⟨j w, hw⟩ w' h, F.map_eq w ⟨j w, hw⟩ rfl]

/-- An embedding that reaches all strata, along a diffeomorphism, has an inverse. -/
def symm {e : P.space.W ≃ₘ^∞⟮𝓡∂ (2 + 1), 𝓡∂ (2 + 1)⟯ Q.space.W} (F : P.Embedding Q e)
    (ha : Function.Bijective F.arc) (hc : Function.Bijective F.coupon) : Q.Embedding P e.symm where
  isClosedEmbedding := e.symm.toHomeomorph.isClosedEmbedding
  contMDiff := e.symm.contMDiff
  isPreserving := F.isPreserving.symm (by simp) e
  arc := (Equiv.ofBijective F.arc ha).symm
  coupon := (Equiv.ofBijective F.coupon hc).symm
  legs_eq c top := by
    have h := F.legs_eq ((Equiv.ofBijective F.coupon hc).symm c) top
    rw [Equiv.ofBijective_apply_symm_apply F.coupon hc c] at h
    have h' : Prod.map (Equiv.ofBijective F.arc ha).symm id ∘ Prod.map F.arc id =
        (id : Fin P.graph.arcs × Bool → _) := by
      ext1 ⟨r, e⟩
      simp
    rw [h, List.map_map, h', List.map_id]
  arc_eq r p hp := by
    have h := F.arc_eq ((Equiv.ofBijective F.arc ha).symm r) p hp
    rw [Equiv.ofBijective_apply_symm_apply F.arc ha r] at h
    rw [h, e.symm_apply_apply]
  coupon_eq c p hp := by
    have h := F.coupon_eq ((Equiv.ofBijective F.coupon hc).symm c) p hp
    rw [Equiv.ofBijective_apply_symm_apply F.coupon hc c] at h
    rw [h, e.symm_apply_apply]
  map_eq w w' h := (F.map_eq w' w (by rw [h, e.apply_symm_apply])).symm

end MappedGraph.Embedding

variable {G : Type w'} [Group G] {φ : FundamentalGroup.Concat X x ≃* G}

/-- Tracks of corresponding strata differ by some element. -/
theorem MappedGraph.differsBy_quot {P Q : MappedGraph X x} {q : Q.Point} {w' : ↥Q.graph.supportᶜ}
    (γ' : Path.Homotopic.Quotient q.1 w') {p : P.Point} {w : ↥P.graph.supportᶜ}
    (γ : Path.Homotopic.Quotient p.1 w) (h : Q.map w' = P.map w) :
    DiffersBy φ γ' γ (quot φ (image γ') ((image γ).cast rfl h)) := by
  have aux : ∀ {y y' : X} (h : y' = y) (α' : Path.Homotopic.Quotient x y')
      (α : Path.Homotopic.Quotient x y),
      φ (.op (FundamentalGroup.fromPath (α'.trans (α.symm.cast h rfl)))) =
        quot φ α' (α.cast rfl h) := by
    rintro y _ rfl α' α
    rw [Path.Homotopic.Quotient.cast_rfl_rfl, Path.Homotopic.Quotient.cast_rfl_rfl]
    rfl
  exact ⟨h.symm, aux h _ _⟩

theorem MappedGraph.DiffersBy.mul_elem {P Q : MappedGraph X x} {q : Q.Point}
    {w' : ↥Q.graph.supportᶜ}
    {γ' : Path.Homotopic.Quotient q.1 w'} {p p' : P.Point} {w : ↥P.graph.supportᶜ}
    {γ : Path.Homotopic.Quotient p.1 w} {γ'' : Path.Homotopic.Quotient p'.1 w} {a : G}
    (h : DiffersBy φ γ' γ'' a) (β : P.Detour p' p) (hβ : β.trans γ = γ'') :
    DiffersBy φ γ' γ (a * GGraph.elem φ β) := by
  have h₁ := h.mul_quot h.1.symm (image γ)
  have h₂ := elem_mul_quot φ β γ (image γ)
  rw [quot_self, mul_one, hβ] at h₂
  rw [h₂, h₁]
  exact differsBy_quot γ' γ h.1.symm

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [RightRigidCategory C] {S : BraidedGCrossed k G C}

section Compose

variable {P Q R : MappedGraph X x} {j : P.space.W → Q.space.W} {j' : Q.space.W → R.space.W}
  (F : P.Embedding Q j) (F' : Q.Embedding R j')
  {τ : ∀ r, Path.Homotopic.Quotient x (P.map (P.graph.copy (.inl r)))} {U : Fin P.graph.arcs → C}
  {τ' : ∀ r, Path.Homotopic.Quotient x (Q.map (Q.graph.copy (.inl r)))} {U' : Fin Q.graph.arcs → C}
  {τ'' : ∀ r, Path.Homotopic.Quotient x (R.map (R.graph.copy (.inl r)))}
  {U'' : Fin R.graph.arcs → C}
  (hτ : ∀ r, τ' (F.arc r) = (τ r).cast rfl (F.map_arc rfl)) (κ : ∀ r, U' (F.arc r) ≅ U r)
  (hτ' : ∀ r, τ'' (F'.arc r) = (τ' r).cast rfl (F'.map_arc rfl)) (κ' : ∀ r, U'' (F'.arc r) ≅ U' r)
  (hτ'' : ∀ r, τ'' (F'.arc (F.arc r)) = (τ r).cast rfl ((F.comp F').map_arc rfl))
  {c : Fin P.graph.coupons} {σ : Path.Homotopic.Quotient x (P.map (P.graph.copy (.inr c)))}
  {σ' : Path.Homotopic.Quotient x (Q.map (Q.graph.copy (.inr (F.coupon c))))}
  {σ'' : Path.Homotopic.Quotient x (R.map (R.graph.copy (.inr (F'.coupon (F.coupon c)))))}
  (hσ : σ' = σ.cast rfl (F.map_coupon rfl)) (hσ' : σ'' = σ'.cast rfl (F'.map_coupon rfl))
  (hσ'' : σ'' = σ.cast rfl ((F.comp F').map_coupon rfl)) (top : Bool)

omit [Preadditive C] [MonoidalCategory C] [RightRigidCategory C] in
theorem arcIso_comp {r'' : Fin R.graph.arcs} {r' : Fin Q.graph.arcs} {r : Fin P.graph.arcs}
    (hr' : r'' = F'.arc r') (hr : r' = F.arc r) :
    arcIso (F.comp F') (fun r => κ' (F.arc r) ≪≫ κ r) (hr'.trans (congrArg F'.arc hr)) =
      arcIso F' κ' hr' ≪≫ arcIso F κ hr := by
  subst hr hr'
  change eqToIso rfl ≪≫ (κ' (F.arc r) ≪≫ κ r) =
    (eqToIso rfl ≪≫ κ' (F.arc r)) ≪≫ (eqToIso rfl ≪≫ κ r)
  simp

/-- The comparisons of the objects of bases are composed. -/
theorem systemIso_comp :
    systemIso (φ := φ) (S := S) (F.comp F') hτ'' (fun r => κ' (F.arc r) ≪≫ κ r) hσ'' top =
      systemIso F' hτ' κ' hσ' top ≪≫ systemIso F hτ κ hσ top := by
  refine Eq.trans ?_ (transIso_id _ _)
  refine Eq.trans (congrArg (tensorIso _ ((F.comp F').length_eq c top)) (funext fun i => ?_))
    (tensorIso_transIso (Functor.leftUnitor (𝟭 C)) (F'.length_eq (F.coupon c) top)
      (F.length_eq c top) ((F.comp F').length_eq c top) _ _)
  refine Eq.trans (congrArg (signedIso _ · _) ?_)
    (signedIso_transIso (Functor.leftUnitor (𝟭 C)) _ _ _ _ (by rw [(F.comp F').get_eq]; rfl))
  exact (congrArg (fun g => (S.action.congrIso _).app _ ≪≫ (S.action.F _).mapIso g)
    (arcIso_comp F F' κ κ' (congrArg Prod.fst (F'.get_eq (F.coupon c) top i))
      (congrArg Prod.fst (F.get_eq c top _)))).trans (S.action.congrIso_trans _ _ _ _).symm

end Compose

theorem systemIso_refl {P : MappedGraph X x}
    {τ : ∀ r, Path.Homotopic.Quotient x (P.map (P.graph.copy (.inl r)))}
    {U : Fin P.graph.arcs → C} {c : Fin P.graph.coupons}
    {σ : Path.Homotopic.Quotient x (P.map (P.graph.copy (.inr c)))}
    (hτ : ∀ r, τ ((MappedGraph.Embedding.refl P).arc r) =
      (τ r).cast rfl ((MappedGraph.Embedding.refl P).map_arc rfl))
    (hσ : σ = σ.cast rfl ((MappedGraph.Embedding.refl P).map_coupon rfl)) (top : Bool) :
    systemIso (φ := φ) (S := S) (.refl P) hτ (fun r => Iso.refl (U r)) hσ top = Iso.refl _ := by
  have h : systemIso (φ := φ) (S := S) (.refl P) hτ (fun r => Iso.refl (U r)) hσ top =
      systemIso (.refl P) hτ (fun r => Iso.refl (U r)) hσ top ≪≫
        systemIso (.refl P) hτ (fun r => Iso.refl (U r)) hσ top :=
    (congrArg (fun κ => systemIso (.refl P) hτ κ hσ top)
      (funext fun r => (Iso.refl_trans (Iso.refl (U r))).symm)).trans
        (systemIso_comp (φ := φ) (S := S) (.refl P) (.refl P) hτ (fun r => Iso.refl (U r)) hτ
          (fun r => Iso.refl (U r)) hτ hσ hσ hσ top)
  have aux : ∀ {A : C} {e : A ≅ A}, e = e ≪≫ e → e = Iso.refl A := fun {A e} h => by
    simpa using (congrArg (e.symm ≪≫ ·) h).symm
  exact aux h

/-- An embedding that fixes the strata of a graph compares the morphisms with themselves. -/
theorem comp_systemIso {P : MappedGraph X x} {j : P.space.W → P.space.W} (F : P.Embedding P j)
    (ha : ∀ r, F.arc r = r) (hc : ∀ c, F.coupon c = c)
    {τ : ∀ r, Path.Homotopic.Quotient x (P.map (P.graph.copy (.inl r)))} {U : Fin P.graph.arcs → C}
    {σ : ∀ c, Path.Homotopic.Quotient x (P.map (P.graph.copy (.inr c)))}
    (m : ∀ c, systemObj φ S τ U (σ c) false ⟶ systemObj φ S τ U (σ c) true)
    (hτ : ∀ r, τ (F.arc r) = (τ r).cast rfl (F.map_arc rfl))
    (c) (hσ : σ (F.coupon c) = (σ c).cast rfl (F.map_coupon rfl)) :
    m (F.coupon c) ≫ (systemIso F hτ (fun r => eqToIso (congrArg U (ha r))) hσ true).hom =
      (systemIso F hτ (fun r => eqToIso (congrArg U (ha r))) hσ false).hom ≫ m c := by
  obtain ⟨h₁, h₂, h₃, arc, coupon, h₄, h₅, h₆, h₇⟩ := F
  obtain rfl : arc = id := funext ha
  obtain rfl : coupon = id := funext hc
  exact (congrArg (fun i => m c ≫ Iso.hom i) (systemIso_refl hτ hσ true)).trans
    ((Category.comp_id _).trans ((Category.id_comp _).symm.trans
      (congrArg (fun i => Iso.hom i ≫ m c) (systemIso_refl hτ hσ false).symm)))

section Pull

variable {P Q : ColouredMappedGraph S φ} {j : P.space.W → Q.space.W} (E : P.Embedding Q j)
  {τ' : ∀ r, Path.Homotopic.Quotient x (Q.map (Q.graph.copy (.inl r)))} {U' : Fin Q.graph.arcs → C}
  (f : Q.colouring.toPrecolouring.Frame τ' U') {q₀ : Fin P.graph.arcs → Q.Point}
  (t : ∀ r, Q.Track (q₀ r) (.inl (E.arc r)))

/-- The colours of a system of tracks, restricted along an embedding. -/
def pullIso {p : P.Point} {r : Fin P.graph.arcs} (γ : P.Track p (.inl r)) (a : G)
    (ha : quot φ (MappedGraph.image γ) ((τ' (E.arc r)).cast rfl (E.map_arc rfl).symm) = a) :
    P.colouring.colour γ ≅ (S.action.F a).obj (U' (E.arc r)) :=
  S.action.leftDivIso (by
      rw [← ha, (MappedGraph.differsBy_quot (t r) γ (E.map_arc rfl)).mul_quot (E.map_arc rfl)]
      simp)
    (E.iso (t r) γ rfl _ (MappedGraph.differsBy_quot (t r) γ (E.map_arc rfl)))
    (f.iso (t r) _ rfl)

theorem compIso_pullIso {q : Q.Point} {r : Fin P.graph.arcs} (γ' : Q.Track q (.inl (E.arc r)))
    {p : P.Point} (γ : P.Track p (.inl r)) {a b c : G} (hb : MappedGraph.DiffersBy φ γ' γ b)
    (ha : quot φ (MappedGraph.image γ) ((τ' (E.arc r)).cast rfl (E.map_arc rfl).symm) = a)
    (hc : quot φ (MappedGraph.image γ') (τ' (E.arc r)) = c) (h : b * a = c) :
    S.action.compIso h (E.iso γ' γ rfl b hb) (pullIso E f t γ a ha) = f.iso γ' c hc := by
  rw [pullIso]
  have hβ := MappedGraph.trans_symm_trans γ' (t r)
  have hb₀ := MappedGraph.differsBy_quot (φ := φ) (t r) γ (E.map_arc rfl)
  have h₀ := hb₀.mul_quot (E.map_arc rfl) ((τ' (E.arc r)).cast rfl (E.map_arc rfl).symm)
  have h₁ := hb.mul_quot (E.map_arc rfl) ((τ' (E.arc r)).cast rfl (E.map_arc rfl).symm)
  have h₂ := MappedGraph.elem_mul_quot φ (p := q) (q := q₀ r) (γ'.trans (t r).symm) (t r)
    (τ' (E.arc r))
  simp only [Path.Homotopic.Quotient.cast_cast, Path.Homotopic.Quotient.cast_rfl_rfl] at h₀ h₁
  rw [hβ] at h₂
  have hb' : GGraph.elem φ (p := q) (q := q₀ r) (γ'.trans (t r).symm) *
      quot φ (MappedGraph.image (t r)) ((MappedGraph.image γ).cast rfl (E.map_arc rfl)) = b := by
    rw [← mul_left_inj, mul_assoc, h₀, h₂, h₁]
  subst hb'
  rw [E.iso_left (γ'.trans (t r).symm) (t r) γ' hβ γ rfl _ _ rfl hb₀ hb, ← S.action.compIso_rfl,
    S.action.compIso_assoc _ _ _ rfl h (by rw [← ha, h₀]) (by rw [h₂, hc]),
    S.action.compIso_leftDivIso]
  exact f.compIso_iso _ _ _ _ _ _ _ _ _ _ _

/-- The colours of a coloured graph inside another are those of the system of tracks of the large
one. -/
def pullFrame : P.colouring.toPrecolouring.Frame
    (fun r => (τ' (E.arc r)).cast rfl (E.map_arc rfl).symm) (fun r => U' (E.arc r)) where
  iso γ a ha := pullIso E f t γ a ha
  compIso_iso {p p' r} β γ γ' hγ a b c ha hb hc h := by
    have hd' := MappedGraph.differsBy_quot (φ := φ) (t r) γ' (E.map_arc rfl)
    have h₁ := hd'.mul_quot (E.map_arc rfl) ((τ' (E.arc r)).cast rfl (E.map_arc rfl).symm)
    simp only [Path.Homotopic.Quotient.cast_cast, Path.Homotopic.Quotient.cast_rfl_rfl] at h₁
    rw [hc] at h₁
    have hd := hd'.mul_elem β hγ
    rw [ha] at hd
    refine S.action.compIso_right_inj h₁ (E.iso (t r) γ' rfl _ hd') ?_
    rw [compIso_pullIso E f t (t r) γ' hd' hc rfl h₁, ← S.action.compIso_assoc _ _ _ rfl
      (by rw [mul_assoc, h, h₁]) h h₁, S.action.compIso_rfl,
      ← E.iso_right (t r) β γ γ' hγ rfl _ a ha hd' hd]
    exact compIso_pullIso E f t (t r) γ hd hb rfl _

variable {σ' : ∀ c, Path.Homotopic.Quotient x (Q.map (Q.graph.copy (.inr c)))}
  {m' : ∀ c, systemObj φ S τ' U' (σ' c) false ⟶ systemObj φ S τ' U' (σ' c) true}

/-- The comparison of the objects of a base of a coupon and of its image. -/
def pullBaseIso (F : P.toMappedGraph.Embedding Q.toMappedGraph j) (c : Fin P.graph.coupons)
    (top : Bool) :
    systemObj φ S τ' U' (σ' (F.coupon c)) top ≅
      systemObj φ S (fun r => (τ' (F.arc r)).cast rfl (F.map_arc rfl).symm) (fun r => U' (F.arc r))
        ((σ' (F.coupon c)).cast rfl (F.map_coupon rfl).symm) top :=
  systemIso F (fun r => by simp) (fun r => Iso.refl _) (by simp) top

/-- The colours and morphisms of a coloured graph inside another are those of the system of tracks
of the large one. -/
def ColouredMappedGraph.Embedding.pullFrame (f : Q.colouring.Frame τ' U' σ' m') :
    P.colouring.Frame (fun r => (τ' (E.arc r)).cast rfl (E.map_arc rfl).symm)
      (fun r => U' (E.arc r)) (fun c => (σ' (E.coupon c)).cast rfl (E.map_coupon rfl).symm)
      (fun c => (pullBaseIso E.toGraphEmbedding c false).inv ≫ m' (E.coupon c) ≫
        (pullBaseIso E.toGraphEmbedding c true).hom) where
  toFrame := GraphHQFT.pullFrame E f.toFrame
    fun r => (Q.exists_track (.inl (E.arc r))).choose_spec.some
  hom_eq {p c} γ a ha := by
    let t : ∀ r, Q.Track _ (.inl (E.arc r)) :=
      fun r => (Q.exists_track (.inl (E.arc r))).choose_spec.some
    obtain ⟨q, ⟨γ'⟩⟩ := Q.exists_track (.inr (E.coupon c))
    have hd := MappedGraph.differsBy_quot (φ := φ) γ' γ (E.map_coupon rfl)
    have h := hd.mul_quot (E.map_coupon rfl)
      ((σ' (E.coupon c)).cast rfl (E.map_coupon rfl).symm)
    rw [ha, Path.Homotopic.Quotient.cast_cast, Path.Homotopic.Quotient.cast_rfl_rfl] at h
    have hb : ∀ top, S.action.compIso h (E.baseIso E.iso γ' γ _ hd top)
        ((GraphHQFT.pullFrame E f.toFrame t).baseIso _ γ a ha top) =
          transIso (Functor.leftUnitor _) (f.toFrame.baseIso (σ' (E.coupon c)) γ' _ rfl top)
            (pullBaseIso E.toGraphEmbedding c top) :=
      fun top => compIso_baseIso E.toGraphEmbedding (κ := fun r => Iso.refl _)
        (σ := fun c => (σ' (E.coupon c)).cast rfl (E.map_coupon rfl).symm) (fun r => by simp)
        (fun c => by simp) (GraphHQFT.pullFrame E f.toFrame t) f.toFrame (w := E.iso)
        (fun {q r'} γ' {p r} γ hr a ha h => by
          subst hr
          refine (compIso_pullIso E f.toFrame t γ' γ ha rfl rfl h).trans ?_
          ext
          simp [transIso, arcIso]) γ' γ hd ha rfl h top
    refine S.action.hom_comp_eq h (E.hom_natural γ' γ _ hd) ?_
    have key := comp_transIso_hom (Functor.leftUnitor _) (f.hom_eq γ' _ rfl)
      (Iso.hom_inv_id_assoc (pullBaseIso E.toGraphEmbedding c false) (m' (E.coupon c) ≫
        (pullBaseIso E.toGraphEmbedding c true).hom)).symm
    rw [hb, hb]
    exact key

end Pull

theorem cast_cast_cast {y y' y'' : X} (h : y' = y) (h' : y'' = y') (h'' : y = y'')
    (γ : Path.Homotopic.Quotient x y) : ((γ.cast rfl h).cast rfl h').cast rfl h'' = γ := by
  subst h h'
  simp

section

variable {P Q R : ColouredMappedGraph S φ} {j : P.space.W → Q.space.W} {j' : Q.space.W → R.space.W}
  {τ : ∀ r, Path.Homotopic.Quotient x (R.map (R.graph.copy (.inl r)))} {U : Fin R.graph.arcs → C}
  {σ : ∀ c, Path.Homotopic.Quotient x (R.map (R.graph.copy (.inr c)))}

theorem pullBaseIso_comp (F : P.toMappedGraph.Embedding Q.toMappedGraph j)
    (F' : Q.toMappedGraph.Embedding R.toMappedGraph j') (hτ) (c : Fin P.graph.coupons) (hσ)
    (top : Bool) :
    systemIso (φ := φ) (S := S) (F.comp F')
        (τ := fun r => ((τ (F'.arc (F.arc r))).cast rfl (F'.map_arc rfl).symm).cast rfl
          (F.map_arc rfl).symm) (τ' := τ) hτ
        (U := fun r => U (F'.arc (F.arc r))) (U' := U)
        (fun r => Iso.refl (U (F'.arc (F.arc r))) ≪≫ Iso.refl (U (F'.arc (F.arc r)))) (c := c)
        (σ := ((σ (F'.coupon (F.coupon c))).cast rfl (F'.map_coupon rfl).symm).cast rfl
          (F.map_coupon rfl).symm) (σ' := σ (F'.coupon (F.coupon c))) hσ top =
      pullBaseIso (φ := φ) (S := S) (τ' := τ) (U' := U) (σ' := σ) F' (F.coupon c) top ≪≫
        pullBaseIso (φ := φ) (S := S)
          (τ' := fun r => (τ (F'.arc r)).cast rfl (F'.map_arc rfl).symm)
          (U' := fun r => U (F'.arc r))
          (σ' := fun c => (σ (F'.coupon c)).cast rfl (F'.map_coupon rfl).symm) F c top :=
  systemIso_comp (φ := φ) (S := S) F F' (U := fun r => U (F'.arc (F.arc r)))
    (U' := fun r => U (F'.arc r)) (U'' := U) _ (fun r => Iso.refl (U (F'.arc (F.arc r)))) _
    (fun r => Iso.refl (U (F'.arc r))) hτ _ _ hσ top

/-- The composite of embeddings, made from a system of tracks. -/
def ColouredMappedGraph.Embedding.compOfFrame (E : P.Embedding Q j) (E' : Q.Embedding R j')
    {m : ∀ c, systemObj φ S τ U (σ c) false ⟶ systemObj φ S τ U (σ c) true}
    (f : R.colouring.Frame τ U σ m) : P.Embedding R (j' ∘ j) :=
  .ofFrames (E.toGraphEmbedding.comp E'.toGraphEmbedding) (E.pullFrame (E'.pullFrame f)) f
    (fun _ => (cast_cast_cast _ _ _ _).symm) (fun r => Iso.refl _ ≪≫ Iso.refl _)
    (fun _ => (cast_cast_cast _ _ _ _).symm) fun c => by
      have aux : ∀ {A₀ A₁ B₀ B₁ D₀ D₁ : C} (m : A₀ ⟶ A₁) {a₀ : A₀ ≅ B₀} {a₁ : A₁ ≅ B₁}
          {b₀ : B₀ ≅ D₀} {b₁ : B₁ ≅ D₁} {s₀ : A₀ ≅ D₀} {s₁ : A₁ ≅ D₁} (_ : s₀ = a₀ ≪≫ b₀)
          (_ : s₁ = a₁ ≪≫ b₁),
          m ≫ s₁.hom = s₀.hom ≫ b₀.inv ≫ (a₀.inv ≫ m ≫ a₁.hom) ≫ b₁.hom := by
        rintro _ _ _ _ _ _ m a₀ a₁ b₀ b₁ _ _ rfl rfl
        simp
      exact aux _ (pullBaseIso_comp _ _ _ _ _ _) (pullBaseIso_comp _ _ _ _ _ _)

end

theorem cast_congr {ι : Type*} {y : ι → X} (τ : ∀ i, Path.Homotopic.Quotient x (y i)) {i i' : ι}
    (h : i = i') {z : X} (hz : z = y i) (hz' : z = y i') :
    (τ i).cast rfl hz = (τ i').cast rfl hz' := by
  subst h
  rfl

section

variable {P Q : ColouredMappedGraph S φ} {j : P.space.W → Q.space.W} {j' : Q.space.W → P.space.W}
  (F : P.toMappedGraph.Embedding Q.toMappedGraph j)
  (F' : Q.toMappedGraph.Embedding P.toMappedGraph j')
  (ha : ∀ r, F.arc (F'.arc r) = r) (hc : ∀ c, F.coupon (F'.coupon c) = c)
  {τ : ∀ r, Path.Homotopic.Quotient x (Q.map (Q.graph.copy (.inl r)))} {U : Fin Q.graph.arcs → C}
  {σ : ∀ c, Path.Homotopic.Quotient x (Q.map (Q.graph.copy (.inr c)))}

/-- The comparison of the objects of bases for an embedding in the opposite direction. -/
def backBaseIso (c : Fin Q.graph.coupons) (top : Bool) :
    systemObj φ S (fun r => (τ (F.arc r)).cast rfl (F.map_arc rfl).symm) (fun r => U (F.arc r))
        ((σ (F.coupon (F'.coupon c))).cast rfl (F.map_coupon rfl).symm) top ≅
      systemObj φ S τ U (σ c) top :=
  systemIso F' (fun r => cast_congr τ (ha r) _ _) (fun r => eqToIso (congrArg U (ha r)))
    (cast_congr σ (hc c) _ _) top

theorem pullBaseIso_comp_backBaseIso
    (m : ∀ c, systemObj φ S τ U (σ c) false ⟶ systemObj φ S τ U (σ c) true) (c) :
    ((pullBaseIso F (F'.coupon c) false).inv ≫ m (F.coupon (F'.coupon c)) ≫
        (pullBaseIso F (F'.coupon c) true).hom) ≫ (backBaseIso F F' ha hc c true).hom =
      (backBaseIso F F' ha hc c false).hom ≫ m c := by
  have aux : ∀ {A₀ A₁ B₀ B₁ D₀ D₁ : C} (m : A₀ ⟶ A₁) (n : D₀ ⟶ D₁) {a₀ : A₀ ≅ B₀}
      {a₁ : A₁ ≅ B₁} {b₀ : B₀ ≅ D₀} {b₁ : B₁ ≅ D₁} {s₀ : A₀ ≅ D₀} {s₁ : A₁ ≅ D₁}
      (_ : s₀ = a₀ ≪≫ b₀) (_ : s₁ = a₁ ≪≫ b₁) (_ : m ≫ s₁.hom = s₀.hom ≫ n),
      (a₀.inv ≫ m ≫ a₁.hom) ≫ b₁.hom = b₀.hom ≫ n := by
    rintro _ _ _ _ _ _ m n a₀ a₁ b₀ b₁ _ _ rfl rfl h
    simpa using a₀.inv ≫= h
  have hτ : ∀ r, τ (F.arc (F'.arc r)) = (τ r).cast rfl ((F'.comp F).map_arc rfl) := fun r =>
    (Path.Homotopic.Quotient.cast_rfl_rfl _).symm.trans (cast_congr τ (ha r) rfl _)
  have hσ : σ (F.coupon (F'.coupon c)) = (σ c).cast rfl ((F'.comp F).map_coupon rfl) :=
    (Path.Homotopic.Quotient.cast_rfl_rfl _).symm.trans (cast_congr σ (hc c) rfl _)
  have hs : ∀ top, systemIso (φ := φ) (S := S) (F'.comp F) hτ
      (fun r => eqToIso (congrArg U (ha r))) hσ top =
        pullBaseIso (φ := φ) (S := S) (τ' := τ) (U' := U) (σ' := σ) F (F'.coupon c) top ≪≫
          backBaseIso F F' ha hc c top := fun top =>
    (congrArg (fun κ => systemIso (φ := φ) (S := S) (F'.comp F) hτ κ hσ top)
      (funext fun r => (Iso.refl_trans (eqToIso (congrArg U (ha r)))).symm)).trans
        (systemIso_comp (φ := φ) (S := S) F' F (U := U) (U' := fun r => U (F.arc r)) (U'' := U)
          (fun r => cast_congr τ (ha r) _ _) (fun r => eqToIso (congrArg U (ha r))) _
          (fun r => Iso.refl (U (F.arc r))) hτ _ _ hσ top)
  exact aux _ _ (hs false) (hs true) (comp_systemIso (F'.comp F) ha hc m hτ c hσ)

end

/-- The inverse of an embedding, made from a system of tracks. -/
def ColouredMappedGraph.Embedding.symmOfFrame {P Q : ColouredMappedGraph S φ}
    {e : P.space.W ≃ₘ^∞⟮𝓡∂ (2 + 1), 𝓡∂ (2 + 1)⟯ Q.space.W} (E : P.Embedding Q e)
    (ha : Function.Bijective E.arc) (hc : Function.Bijective E.coupon)
    {τ : ∀ r, Path.Homotopic.Quotient x (Q.map (Q.graph.copy (.inl r)))} {U : Fin Q.graph.arcs → C}
    {σ : ∀ c, Path.Homotopic.Quotient x (Q.map (Q.graph.copy (.inr c)))}
    {m : ∀ c, systemObj φ S τ U (σ c) false ⟶ systemObj φ S τ U (σ c) true}
    (f : Q.colouring.Frame τ U σ m) : Q.Embedding P e.symm :=
  .ofFrames (E.toGraphEmbedding.symm ha hc) f (E.pullFrame f)
    (fun r => cast_congr τ (Equiv.ofBijective_apply_symm_apply E.arc ha r) _ _)
    (fun r => eqToIso (congrArg U (Equiv.ofBijective_apply_symm_apply E.arc ha r)))
    (fun c => cast_congr σ (Equiv.ofBijective_apply_symm_apply E.coupon hc c) _ _)
    (pullBaseIso_comp_backBaseIso E.toGraphEmbedding (E.toGraphEmbedding.symm ha hc)
      (Equiv.ofBijective_apply_symm_apply E.arc ha)
      (Equiv.ofBijective_apply_symm_apply E.coupon hc) m)

namespace ColouredMappedGraph.Embedding

/-- The identity carries a coloured `G`-graph into itself. -/
def refl (P : ColouredMappedGraph S φ) : P.Embedding P id :=
  let f := P.colouring.frameOfTracks fun e => (P.exists_track e).choose_spec.some
  .ofFrames (.refl P.toMappedGraph) f f (fun _ => (Path.Homotopic.Quotient.cast_rfl_rfl _).symm)
    (fun _ => eqToIso rfl) (fun _ => (Path.Homotopic.Quotient.cast_rfl_rfl _).symm)
    fun c => comp_systemIso (.refl P.toMappedGraph) (fun _ => rfl) (fun _ => rfl) _ _ c _

/-- Embeddings of coloured `G`-graphs are composed. -/
def comp {P Q R : ColouredMappedGraph S φ} {j : P.space.W → Q.space.W} {j' : Q.space.W → R.space.W}
    (E : P.Embedding Q j) (E' : Q.Embedding R j') : P.Embedding R (j' ∘ j) :=
  E.compOfFrame E' (R.colouring.frameOfTracks fun e => (R.exists_track e).choose_spec.some)

/-- An embedding that reaches all strata, along a diffeomorphism, has an inverse. -/
def symm {P Q : ColouredMappedGraph S φ} {e : P.space.W ≃ₘ^∞⟮𝓡∂ (2 + 1), 𝓡∂ (2 + 1)⟯ Q.space.W}
    (E : P.Embedding Q e) (ha : Function.Bijective E.arc) (hc : Function.Bijective E.coupon) :
    Q.Embedding P e.symm :=
  E.symmOfFrame ha hc (Q.colouring.frameOfTracks fun e => (Q.exists_track e).choose_spec.some)

end ColouredMappedGraph.Embedding

end FurtherTheory.GraphHQFT
