import Canon.Lemmas.InfinityCat.CylinderNerve
import Canon.Lemmas.InfinityCat.KanExtension.ColimitTransport

/-!
# Colimit cones and coCartesian homotopies over the nerve of a category

Over the nerve of a category every homotopy of the images of cones extends to families of cones.
So the end of a coCartesian homotopy from a colimit cone is a colimit cone, and conversely the
start is one if the end is and the apex moves over an isomorphism (Lurie, *Higher topos theory*,
Proposition 4.3.1.9).  Over any quasicategory a cone is a colimit cone as soon as all its
transports into single fibres have fillers there (Proposition 4.3.1.10).

## Main results

* `InfinityCat.NerveCone.IsColimitOver.atEnd_one_of_nerve`
* `InfinityCat.NerveCone.IsColimitOver.atEnd_zero_of_nerve`
* `InfinityCat.NerveCone.isColimitOver_of_transport_fibre`
-/

universe v u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

noncomputable section

namespace InfinityCat

/-- The map of a natural transformation, with the interval as the first factor. -/
def leftHomotopy {J D : Type u} [Category.{v} J] [Category.{v} D] {F F' : J ⥤ D} (α : F ⟶ F') :
    Δ[1] ⊗ nerve J ⟶ nerve D :=
  lift (snd _ _) (fst _ _) ≫ nerveHomotopy α

section

variable {J J' D : Type u} [Category.{v} J] [Category.{v} J'] [Category.{v} D] {F F' : J ⥤ D}

/-- At the end `0` it is the nerve of the source. -/
theorem atEnd_zero_leftHomotopy (α : F ⟶ F') : atEnd 0 (leftHomotopy α) = nerveMap F :=
  Eq.trans rfl (ι₀_nerveHomotopy α)

/-- At the end `1` it is the nerve of the target. -/
theorem atEnd_one_leftHomotopy (α : F ⟶ F') : atEnd 1 (leftHomotopy α) = nerveMap F' :=
  Eq.trans rfl (ι₁_nerveHomotopy α)

/-- Its component at an object is the component of the transformation. -/
theorem component_leftHomotopy (α : F ⟶ F') (j : J) :
    component (leftHomotopy α) (nerveEquiv.symm j) = ComposableArrows.mk₁ (α.app j) := by
  refine Eq.trans (congrArg SSet.yonedaEquiv ?_) (component_nerveHomotopy α j)
  rw [leftHomotopy, ← Category.assoc, comp_lift, lift_snd, lift_fst]

/-- Restriction along the nerve of a functor is whiskering. -/
theorem whiskerLeft_comp_leftHomotopy (A : J' ⥤ J) (α : F ⟶ F') :
    Δ[1] ◁ nerveMap A ≫ leftHomotopy α = leftHomotopy (Functor.whiskerLeft A α) := by
  rw [leftHomotopy, leftHomotopy, ← whiskerRight_nerveMap_comp_nerveHomotopy A α]
  rfl

/-- Transformations with the same components have the same map. -/
theorem leftHomotopy_congr {G G' : J ⥤ D} {α : F ⟶ F'} {β : G ⟶ G'} (hF : F = G) (hF' : F' = G')
    (h : ∀ j, HEq (α.app j) (β.app j)) : leftHomotopy α = leftHomotopy β := by
  subst hF hF'
  obtain rfl : α = β := NatTrans.ext (funext fun j ↦ eq_of_heq (h j))
  rfl

/-- Every homotopy of maps between nerves is the map of a natural transformation. -/
theorem exists_eq_leftHomotopy (H : Δ[1] ⊗ nerve J ⟶ nerve D) (h₀ : atEnd 0 H = nerveMap F)
    (h₁ : atEnd 1 H = nerveMap F') : ∃ α : F ⟶ F', H = leftHomotopy α := by
  let H' : nerve J ⊗ Δ[1] ⟶ nerve D := lift (snd _ _) (fst _ _) ≫ H
  have e₀ : ι₀ ≫ H' = nerveMap F := Eq.trans rfl h₀
  have e₁ : ι₁ ≫ H' = nerveMap F' := Eq.trans rfl h₁
  refine ⟨homotopyTransformation H' e₀ e₁, ?_⟩
  rw [leftHomotopy, ← eq_nerveHomotopy H' e₀ e₁]
  rfl

end

namespace NerveCone

variable {K D : Type u} [Category.{v} K] [Category.{v} D] {r : ℕ}

/-- The arrow from the vertex `0` to the vertex `1` in the right part of `K ⋆ [r + 1]`. -/
abbrev zeroToOne (K : Type u) [Category.{v} K] (r : ℕ) :
    (Join.right 0 : Join K (Fin (r + 2))) ⟶ Join.right (0 : Fin (r + 1)).succ :=
  (Join.inclRight K (Fin (r + 2))).map (homOfLE (Fin.zero_le _))

/-- The chain of the values of a functor on `K ⋆ [r + 1]` at the vertices other than `0`. -/
abbrev tail (G : Join K (Fin (r + 2)) ⥤ D) : ComposableArrows D r :=
  Fin.strictMono_succ.monotone.functor ⋙ Join.inclRight K (Fin (r + 2)) ⋙ G

section

variable (G : Join K (Fin (r + 2)) ⥤ D) (F : Join K (Fin 1) ⥤ D)
  (ψ : F.obj (.right 0) ⟶ G.obj (.right 0))

/-- The right part of a functor whose cone at the vertex `0` is replaced. -/
abbrev replacedRight : ComposableArrows D (r + 1) :=
  (tail G).precomp (ψ ≫ G.map (zeroToOne K r))

/-- A functor on `K ⋆ [r + 1]` with its cone at the vertex `0` replaced along an arrow of the
apexes. -/
def replaceCone : Join K (Fin (r + 2)) ⥤ D :=
  Join.mkFunctor (Join.inclLeft K (Fin 1) ⋙ F) (replacedRight G F ψ)
    { app := fun x ↦ F.map (Join.edge x.1 0) ≫
        (replacedRight G F ψ).map (homOfLE (Fin.zero_le x.2))
      naturality := fun x y g ↦ by
        change F.map ((Join.inclLeft K (Fin 1)).map g.1) ≫ F.map (Join.edge y.1 0) ≫ _ =
          (F.map (Join.edge x.1 0) ≫ _) ≫ (replacedRight G F ψ).map g.2
        refine (F.map_comp_assoc _ _ _).symm.trans (Eq.trans ?_ ((congrArg
          (F.map (Join.edge x.1 0) ≫ ·) ((replacedRight G F ψ).map_comp (homOfLE (Fin.zero_le x.2)) g.2)).trans
            (Category.assoc _ _ _).symm))
        rfl }

/-- The new functor has the given cone at the vertex `0`. -/
theorem inclZero_comp_replaceCone : inclZero K (r + 1) ⋙ replaceCone G F ψ = F := by
  refine CategoryTheory.Functor.hext (fun a ↦ ?_) fun a b f ↦ ?_
  · rcases a with a | a
    · rfl
    · obtain rfl : a = 0 := Subsingleton.elim (α := Fin 1) _ _
      rfl
  · cases f with
    | left a b g => rfl
    | right a b g =>
      obtain rfl : a = 0 := Subsingleton.elim (α := Fin 1) _ _
      obtain rfl : b = 0 := Subsingleton.elim (α := Fin 1) _ _
      obtain rfl : g = 𝟙 0 := Subsingleton.elim _ _
      exact heq_of_eq (F.map_id _).symm
    | edge c d =>
      obtain rfl : d = 0 := Subsingleton.elim (α := Fin 1) _ _
      exact heq_of_eq ((congrArg (F.map (Join.edge c 0) ≫ ·)
        ((replacedRight G F ψ).map_id 0)).trans (Category.comp_id _))

/-- The identity on the new right part after the vertex `0`, with a given arrow at `0`. -/
theorem exists_rightHom (φ : F.obj (.right 0) ⟶ G.obj (.right 0))
    (h : φ = ψ) : ∃ τ : replacedRight G F ψ ⟶ Join.inclRight K (Fin (r + 2)) ⋙ G,
      τ.app 0 = φ ∧ ∀ j : Fin (r + 1), τ.app j.succ = 𝟙 _ := by
  subst h
  refine ⟨ComposableArrows.homMk (Fin.cases φ fun j ↦ 𝟙 _) fun i hi ↦ ?_, rfl, fun j ↦ rfl⟩
  rcases i with _ | i
  · change (φ ≫ G.map (zeroToOne K r)) ≫ 𝟙 _ = φ ≫ G.map _
    exact Category.comp_id _
  · change G.map _ ≫ 𝟙 _ = 𝟙 _ ≫ G.map _
    rw [Category.comp_id, Category.id_comp]
    rfl

/-- The identity on the old right part after the vertex `0`, with a given arrow at `0`. -/
theorem exists_rightHom' (φ : G.obj (.right 0) ⟶ F.obj (.right 0)) (h : φ ≫ ψ = 𝟙 _) :
    ∃ τ : Join.inclRight K (Fin (r + 2)) ⋙ G ⟶ replacedRight G F ψ,
      τ.app 0 = φ ∧ ∀ j : Fin (r + 1), τ.app j.succ = 𝟙 _ := by
  refine ⟨ComposableArrows.homMk (Fin.cases φ fun j ↦ 𝟙 _) fun i hi ↦ ?_, rfl, fun j ↦ rfl⟩
  rcases i with _ | i
  · change G.map (zeroToOne K r) ≫ 𝟙 _ = φ ≫ ψ ≫ G.map (zeroToOne K r)
    rw [reassoc_of% h, Category.comp_id]
  · change G.map _ ≫ 𝟙 _ = 𝟙 _ ≫ G.map _
    rw [Category.comp_id, Category.id_comp]
    rfl

/-- A map of cones into the restriction of a functor extends to a map into the functor. -/
theorem exists_extend_start (θ : F ⟶ inclZero K (r + 1) ⋙ G) (h : θ.app (.right 0) = ψ) :
    ∃ τ : replaceCone G F ψ ⟶ G, (∀ j, HEq (τ.app ((inclZero K (r + 1)).obj j)) (θ.app j)) ∧
      ∀ j : Fin (r + 1), HEq (τ.app (.right j.succ)) (𝟙 (G.obj (.right j.succ))) := by
  obtain ⟨τr, hτ₀, hτs⟩ := exists_rightHom G F ψ (θ.app (.right 0)) h
  refine ⟨Join.mkNatTrans
    { app := fun k ↦ θ.app (.left k)
      naturality := fun k k' g ↦ θ.naturality ((Join.inclLeft K (Fin 1)).map g) } τr
    (NatTrans.ext (funext fun ⟨k, i⟩ ↦ ?_)), fun j ↦ ?_, fun j ↦ heq_of_eq (hτs j)⟩
  · have e := θ.naturality (Join.edge k (0 : Fin 1))
    have e' := τr.naturality (homOfLE (Fin.zero_le i))
    change (F.map (Join.edge k 0) ≫ _) ≫ τr.app i = θ.app (.left k) ≫ G.map (Join.edge k i)
    refine (Category.assoc _ _ _).trans ((congrArg (F.map (Join.edge k 0) ≫ ·)
      (e'.trans (congrArg (· ≫ _) hτ₀))).trans ?_)
    refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) e).trans ?_)
    refine (Category.assoc _ _ _).trans (congrArg (θ.app (.left k) ≫ ·) ?_)
    exact (G.map_comp _ _).symm.trans (congrArg G.map rfl)
  · rcases j with k | i
    · exact HEq.rfl
    · obtain rfl : i = 0 := Subsingleton.elim (α := Fin 1) _ _
      exact heq_of_eq hτ₀

/-- A map of cones out of the restriction of a functor extends to a map out of the functor. -/
theorem exists_extend_end (θ : inclZero K (r + 1) ⋙ G ⟶ F) (h : θ.app (.right 0) ≫ ψ = 𝟙 _) :
    ∃ τ : G ⟶ replaceCone G F ψ, (∀ j, HEq (τ.app ((inclZero K (r + 1)).obj j)) (θ.app j)) ∧
      ∀ j : Fin (r + 1), HEq (τ.app (.right j.succ)) (𝟙 (G.obj (.right j.succ))) := by
  obtain ⟨τr, hτ₀, hτs⟩ := exists_rightHom' G F ψ (θ.app (.right 0)) h
  refine ⟨Join.mkNatTrans
    { app := fun k ↦ θ.app (.left k)
      naturality := fun k k' g ↦ θ.naturality ((Join.inclLeft K (Fin 1)).map g) } τr
    (NatTrans.ext (funext fun ⟨k, i⟩ ↦ ?_)), fun j ↦ ?_, fun j ↦ heq_of_eq (hτs j)⟩
  · have e := θ.naturality (Join.edge k (0 : Fin 1))
    have e' := τr.naturality (homOfLE (Fin.zero_le i))
    change G.map (Join.edge k i) ≫ τr.app i = θ.app (.left k) ≫ F.map (Join.edge k 0) ≫
      (replacedRight G F ψ).map (homOfLE (Fin.zero_le i))
    refine Eq.trans ?_ ((congrArg (· ≫ _) e).trans (Category.assoc _ _ _))
    refine Eq.trans ?_ ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·)
      (e'.trans (congrArg (· ≫ _) hτ₀)))|>.trans (Category.assoc _ _ _).symm)
    exact congrArg (· ≫ τr.app i) ((congrArg G.map rfl).trans (G.map_comp _ _))
  · rcases j with k | i
    · exact HEq.rfl
    · obtain rfl : i = 0 := Subsingleton.elim (α := Fin 1) _ _
      exact heq_of_eq hτ₀

end

variable {X : SSet.{max u v}} {p : X ⟶ nerve D}

/-- An edge of a nerve given by a component that is an identity is degenerate. -/
theorem component_leftHomotopy_eq_σ {J : Type u} [Category.{v} J] {F F' : J ⥤ D} (α : F ⟶ F')
    (j : J) (h : HEq (α.app j) (𝟙 (F'.obj j))) (hj : F.obj j = F'.obj j) :
    component (leftHomotopy α) (nerveEquiv.symm j) =
      (nerve D).σ 0 ((nerveMap F').app _ (nerveEquiv.symm j)) := by
  rw [component_leftHomotopy]
  refine Eq.trans ?_ ((nerve.σ₀_mk₀_eq (F'.obj j)).symm.trans
    (congrArg ((nerve D).σ 0) (ComposableArrows.ext₀ rfl :
      ComposableArrows.mk₀ (F'.obj j) = (nerveMap F').app (op ⦋0⦌) (nerveEquiv.symm j))))
  have key : ∀ {a b : D} (f : a ⟶ b), a = b → HEq f (𝟙 b) →
      ComposableArrows.mk₁ f = ComposableArrows.mk₁ (𝟙 b) := by
    rintro a b f rfl h
    rw [eq_of_heq h]
  exact key _ hj h

/-- **The end of a coCartesian homotopy from a colimit cone is a colimit cone.** -/
theorem IsColimitOver.atEnd_one_of_nerve [InnerFibration p]
    {H : Δ[1] ⊗ nerve (Join K (Fin 1)) ⟶ X} (hF : IsColimitOver p (atEnd 0 H))
    (hH : ∀ v, IsCoCartesianEdge p (component H v)) : IsColimitOver p (atEnd 1 H) := by
  refine hF.atEnd_one hH fun r w hw ↦ ?_
  let G := functorOfNerveMap w
  let F := functorOfNerveMap (atEnd 0 H ≫ p)
  obtain ⟨θ, hθ⟩ := exists_eq_leftHomotopy (F := F) (F' := inclZero K (r + 1) ⋙ G) (H ≫ p)
    ((Category.assoc _ _ _).symm.trans (nerveMap_functorOfNerveMap _).symm) (by
      refine (Category.assoc _ _ _).symm.trans (hw.symm.trans ?_)
      exact congrArg (nerveMap _ ≫ ·) (nerveMap_functorOfNerveMap w).symm)
  obtain ⟨τ, hτ, hτs⟩ := exists_extend_start G F _ θ rfl
  refine ⟨leftHomotopy τ, ?_, ?_, fun j ↦ ?_⟩
  · rw [atEnd_one_leftHomotopy, nerveMap_functorOfNerveMap]
  · rw [whiskerLeft_comp_leftHomotopy, hθ]
    exact leftHomotopy_congr (inclZero_comp_replaceCone G F _) rfl hτ
  · conv_rhs => rw [← nerveMap_functorOfNerveMap w]
    exact component_leftHomotopy_eq_σ τ _ (hτs j) rfl

/-- **The start of a coCartesian homotopy to a colimit cone is a colimit cone** over a
coCartesian fibration, if the apex moves over an isomorphism. -/
theorem IsColimitOver.atEnd_zero_of_nerve (hp : IsCoCartesianFibration p)
    {H : Δ[1] ⊗ nerve (Join K (Fin 1)) ⟶ X} (hF : IsColimitOver p (atEnd 1 H))
    (hH : ∀ v, IsCoCartesianEdge p (component H v))
    (hapex : IsIso (ComposableArrows.hom
      (p.app _ (component H (rightVertex K 0 0)) : ComposableArrows D 1))) :
    IsColimitOver p (atEnd 0 H) := by
  intro r f w hfw hf
  let G := functorOfNerveMap w
  let F := functorOfNerveMap (atEnd 1 H ≫ p)
  have hw : nerveMap (inclZero K (r + 1)) ≫ w = atEnd 0 H ≫ p := by
    rw [← hf, Category.assoc, hfw]
    rfl
  obtain ⟨θ, hθ⟩ := exists_eq_leftHomotopy (F := inclZero K (r + 1) ⋙ G) (F' := F) (H ≫ p) (by
      refine (Category.assoc _ _ _).symm.trans (hw.symm.trans ?_)
      exact congrArg (nerveMap _ ≫ ·) (nerveMap_functorOfNerveMap w).symm)
    ((Category.assoc _ _ _).symm.trans (nerveMap_functorOfNerveMap _).symm)
  have : IsIso (θ.app (.right 0)) := by
    have e : p.app _ (component H (rightVertex K 0 0)) =
        ComposableArrows.mk₁ (θ.app (.right 0)) := by
      rw [← component_leftHomotopy θ, ← hθ]
      exact (SSet.yonedaEquiv_comp _ _).symm
    rw [e] at hapex
    exact hapex
  obtain ⟨ψ, hψ, -⟩ := this.out
  obtain ⟨τ, hτ, hτs⟩ := exists_extend_end G F ψ θ hψ
  have := hp.1
  refine exists_extension_of_homotopy hp hH f w hfw hf (leftHomotopy τ) ?_ ?_ ?_ ?_
  · rw [atEnd_zero_leftHomotopy, nerveMap_functorOfNerveMap]
  · rw [whiskerLeft_comp_leftHomotopy, hθ]
    exact leftHomotopy_congr rfl (inclZero_comp_replaceCone G F _) hτ
  · intro e he hpe
    exact he.invStruct_of_degenerate
      (hpe.trans (component_leftHomotopy_eq_σ τ (.right (Fin.last r).succ) (hτs _) rfl))
  · intro f₁ hf₁ hf₁F
    exact hF r f₁ _ hf₁ hf₁F

variable {S : SSet.{max u v}} {q : X ⟶ S}

/-- The arrows of `K ⋆ [r]` to the last vertex. -/
def toLast (K : Type u) [Category.{v} K] (r : ℕ) :
    𝟭 (Join K (Fin (r + 1))) ⟶ (Functor.const _).obj (Join.right (Fin.last r)) where
  app
    | .left k => Join.edge k _
    | .right j => (Join.inclRight K _).map (homOfLE (Fin.le_last j))
  naturality {a b} f := by
    cases f with
    | left a b g => exact Subsingleton.elim (α := Join.left a ⟶ Join.right _) _ _
    | right a b g => exact ULift.down_injective (Subsingleton.elim _ _)
    | edge c d => exact Subsingleton.elim (α := Join.left c ⟶ Join.right _) _ _

/-- **A cone is a colimit cone when its transports into fibres fill there.**  Over a coCartesian
fibration over a quasicategory it is enough that every coCartesian homotopy from the cone whose
end lies in a fibre ends at a colimit cone of that fibre. -/
theorem isColimitOver_of_transport_fibre (hq : IsCoCartesianFibration q) [Quasicategory S]
    {F : nerve (Join K (Fin 1)) ⟶ X}
    (h : ∀ (H : Δ[1] ⊗ nerve (Join K (Fin 1)) ⟶ X) (s : S _⦋0⦌)
      (F' : nerve (Join K (Fin 1)) ⟶ (fibre q s : SSet.{max u v})),
      atEnd 0 H = F → (∀ v, IsCoCartesianEdge q (component H v)) →
        atEnd 1 H = F' ≫ (fibre q s).ι →
          IsColimitOver (Limits.terminal.from (fibre q s : SSet.{max u v})) F') :
    IsColimitOver q F := by
  intro r f w hfw hf
  have := hq.1
  let W : Δ[1] ⊗ nerve (Join K (Fin (r + 2))) ⟶ S := leftHomotopy (toLast K (r + 1)) ≫ w
  let s : S _⦋0⦌ := w.app _ (rightVertex K (r + 1) (Fin.last _))
  have hW₀ : atEnd 0 W = w := by
    refine (Category.assoc _ _ _).symm.trans ?_
    change atEnd 0 (leftHomotopy (toLast K (r + 1))) ≫ w = w
    rw [atEnd_zero_leftHomotopy]
    exact (congrArg (· ≫ w) (nerveFunctor.map_id (Cat.of (Join K (Fin (r + 2)))))).trans
      (Category.id_comp w)
  have hW₁ : atEnd 1 W = const s := by
    refine (Category.assoc _ _ _).symm.trans ?_
    change atEnd 1 (leftHomotopy (toLast K (r + 1))) ≫ w = const s
    rw [atEnd_one_leftHomotopy, nerveMap_const]
    exact SSet.const_comp _ _
  obtain ⟨H, hHq, -, hH₀, hH⟩ := hq.exists_transport_of_mono
    ((⊥ : (nerve (Join K (Fin 1))).Subcomplex).ι) F
    (Δ[1] ◁ nerveMap (inclZero K (r + 1)) ≫ W)
    (snd _ _ ≫ Subfunctor.ι _ ≫ F)
    (by
      rw [← atEnd, atEnd_whiskerLeft, hW₀, ← hf, Category.assoc, hfw]
      rfl)
    (by ext d ⟨_, z⟩; exact z.2.elim) (by ext d z; exact z.2.elim) (fun z ↦ z.2.elim)
  refine exists_extension_of_homotopy hq hH f w hfw (hf.trans hH₀.symm) W hW₀ hHq.symm ?_ ?_
  · intro e he hpe
    refine he.invStruct_of_degenerate (s := s) (hpe.trans ?_)
    rw [component, ← Category.assoc, SSet.yonedaEquiv_comp, ← component,
      component_leftHomotopy]
    refine (congrArg (w.app _) ?_).trans (σ_naturality_apply w (0 : Fin 1)
      (rightVertex K (r + 1) (Fin.last _)))
    exact (congrArg ComposableArrows.mk₁ (ULift.down_injective (Subsingleton.elim _ _))).trans
      (nerve.σ₀_mk₀_eq _).symm
  · intro f₁ hf₁ hf₁H
    rw [hW₁, comp_const] at hf₁
    have hH₁ : atEnd 1 H ≫ q = const s := by
      rw [← hf₁H, Category.assoc, hf₁, comp_const]
    obtain ⟨G, hG, -⟩ := h H s (Subcomplex.lift _ (range_le_fibre q s _ hH₁)) hH₀ hH
      (Subcomplex.lift_ι _ _).symm r (Subcomplex.lift _ (range_le_fibre q s _ hf₁))
      (Limits.terminal.from _) (Limits.terminal.hom_ext _ _) (by
        rw [← cancel_mono (fibre q s).ι, Category.assoc, Subcomplex.lift_ι, Subcomplex.lift_ι,
          hf₁H])
    refine ⟨G ≫ (fibre q s).ι, ?_, by rw [Category.assoc, fibre_ι_comp, comp_const, hW₁]⟩
    rw [reassoc_of% hG, Subcomplex.lift_ι]

end NerveCone

end InfinityCat
