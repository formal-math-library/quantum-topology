import Canon.Lemmas.InfinityCat.CoherentSubcategory
import Canon.Lemmas.InfinityCat.PathObjectLocalization.MixedSimplex
import Mathlib.AlgebraicTopology.SimplicialSet.Monoidal

/-!
# The homotopy from powers to vertices

For a simplex `σ` of the coherent nerve of a simplicial category with powers, the mixed diagrams
form a homotopy, on the nerve of frames, from the functor on frames of `σ`, read in the coherent
nerve, to the composite of the projection with `σ`.  Its edge at a frame is a projection of a
power.  For a chain of maps the diagonals form a homotopy in the nerve itself.

## Main definitions and results

* `CoherentNerve.Powers.mix`, with `ι₀_mix`, `ι₁_mix`, `component_mix` and its naturality.
* `CoherentNerve.Powers.diagHomotopy`, with the same.
-/

universe w w' v u

open CategoryTheory Simplicial SimplicialCategory MonoidalCategory CartesianMonoidalCategory
  Opposite InfinityCat SSet

namespace CoherentNerve

variable {n l : ℕ}

/-- Pulling a chain back pulls the morphism of frames back. -/
theorem mixHom_push (c : ComposableArrows (Frame.{w} n) l) (g : Fin (l + 1) →o Fin 2) {l' : ℕ}
    (φ : Fin (l' + 1) →o Fin (l + 1)) {a b : Fin (l' + 1)} {d : SimplexCategoryᵒᵖ}
    (S : (Chains (ULift.up.{v} a) (ULift.up b)).obj d) (ha : g (φ a) = 0) (hb : g (φ b) = 1) :
    mixHom (g := g.comp φ) (c.whiskerLeft φ.monotone.functor) S ha hb =
      mixHom c (Chains.push φ.uliftMap S) ha hb := by
  have key : ∀ t, lastZero g (φ a) ((Chains.push φ.uliftMap S).obj t).I =
      φ (lastZero (g.comp φ) a (S.obj t).I) := fun t => by
    refine lastZero_eq (φ.monotone (le_lastZero _ a _))
      (lastZero_mem (g := g.comp φ) ha (S.obj t).left).1
      ⟨_, (lastZero_mem (g := g.comp φ) ha (S.obj t).left).2, rfl⟩ ?_
    rintro s hs ⟨z, hz, hzs⟩
    obtain rfl : φ z.down = s := congrArg ULift.down hzs
    exact φ.monotone (le_lastZero_of_mem (g := g.comp φ) a hs hz)
  refine Frame.hom_ext (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun t => ?_)))
    fun t => ?_
  · exact (map_congr_zero c _ _ (key t)).1.symm
  · refine congrArg₂ (· ∪ ·) (map_congr_zero c _ _ (key t)).2.symm ?_
    refine Set.ext fun i => ⟨?_, ?_⟩
    · rintro ⟨z, ⟨hz, hzS⟩, e⟩
      exact ⟨φ.uliftMap z, ⟨hz, z, hzS, rfl⟩, e⟩
    · rintro ⟨_, ⟨hz, z, hzS, rfl⟩, e⟩
      exact ⟨z, ⟨hz, hzS⟩, e⟩

/-- Moving the vertices moves the morphism of frames. -/
theorem mixHom_map_frame {k : ℕ} (α : Fin (k + 1) →o Fin (n + 1))
    (c : ComposableArrows (Frame.{w} k) l) {g : Fin (l + 1) →o Fin 2} {a b : Fin (l + 1)}
    {d : SimplexCategoryᵒᵖ} (S : (Chains (ULift.up.{v} a) (ULift.up b)).obj d) (ha : g a = 0)
    (hb : g b = 1) :
    mixHom (c ⋙ Frame.map α) S ha hb = (Frame.map α).map (mixHom c S ha hb) :=
  Frame.hom_ext rfl fun _ => ((Set.image_union _ _ _).trans
    (congrArg₂ (· ∪ ·) rfl (Set.image_image _ _ _))).symm

/-- Moving the vertices moves the paths. -/
theorem frameChain_pushHom_map {k : ℕ} (α : Fin (k + 1) →o Fin (n + 1))
    (c : ComposableArrows (Frame.{w} k) l) {a b : Fin (l + 1)} {d : SimplexCategory}
    (S : (Chains (ULift.up.{v} a) (ULift.up b)).obj (op d)) :
    frameChain.{w, v} (x := ⟨d, α (c.obj a).index⟩) (y := ⟨d, α (c.obj b).index⟩)
        (pushHom (d := op d) (c ⋙ Frame.map α) S) =
      Chains.push α.uliftMap (frameChain (x := ⟨d, (c.obj a).index⟩) (y := ⟨d, (c.obj b).index⟩)
        (pushHom (d := op d) c S)) :=
  Chains.ext fun _ => Set.ext fun _ =>
    ⟨fun ⟨s, hs, e⟩ => ⟨⟨(c.obj s.down).index⟩, ⟨s, hs, rfl⟩, ULift.down_injective e⟩,
      fun ⟨_, ⟨s, hs, e⟩, e'⟩ =>
        ⟨s, hs, (congrArg α e).trans (congrArg ULift.down e')⟩⟩

/-- The paths of a pulled back chain. -/
theorem frameChain_pushHom_push (c : ComposableArrows (Frame.{w} n) l) {l' : ℕ}
    (φ : Fin (l' + 1) →o Fin (l + 1)) {a b : Fin (l' + 1)} {d : SimplexCategory}
    (S : (Chains (ULift.up.{v} a) (ULift.up b)).obj (op d)) :
    frameChain.{w, v} (x := ⟨d, (c.obj (φ a)).index⟩) (y := ⟨d, (c.obj (φ b)).index⟩)
        (pushHom (d := op d) (c.whiskerLeft φ.monotone.functor) S) =
      frameChain (x := ⟨d, (c.obj (φ a)).index⟩) (y := ⟨d, (c.obj (φ b)).index⟩)
        (pushHom (d := op d) c (Chains.push φ.uliftMap S)) :=
  Chains.ext fun _ => Set.ext fun _ =>
    ⟨fun ⟨s, hs, e⟩ => ⟨φ.uliftMap s, ⟨s, hs, rfl⟩, e⟩,
      fun ⟨_, ⟨s, hs, rfl⟩, e⟩ => ⟨s, hs, e⟩⟩

/-- The vertices of a chain of frames, as a monotone map. -/
def indexMap (c : ComposableArrows (Frame.{w} n) l) : Fin (l + 1) →o Fin (n + 1) :=
  ⟨fun a => (c.obj a).index, fun _ _ h => index_le c h⟩

/-- The paths between vertices are the images. -/
theorem frameChain_pushHom (c : ComposableArrows (Frame.{w} n) l) {a b : Fin (l + 1)}
    {d : SimplexCategory} (S : (Chains (ULift.up.{v} a) (ULift.up b)).obj (op d)) :
    frameChain.{w, v} (x := ⟨d, (c.obj a).index⟩) (y := ⟨d, (c.obj b).index⟩)
        (pushHom (d := op d) c S) =
      Chains.push (indexMap c).uliftMap S :=
  Chains.ext fun _ => Set.ext fun _ =>
    ⟨fun ⟨s, hs, e⟩ => ⟨s, hs, ULift.down_injective e⟩,
      fun ⟨s, hs, e⟩ => ⟨s, hs, congrArg ULift.down e⟩⟩

namespace Powers

variable {C : Type u} [Category.{v} C] [SimplicialCategory C] (P : Powers C)
  (σ : EnrichedFunctor SSet.{v} (SimplicialThickening (ULift.{v} (Fin (n + 1)))) C)

/-- Pulling the chain back pulls the mixed diagram back. -/
theorem mixDiagram_toFunctor_push (c : ComposableArrows (Frame.{w} n) l)
    (g : Fin (l + 1) →o Fin 2) {l' : ℕ} (φ : Fin (l' + 1) →o Fin (l + 1)) :
    (P.mixDiagram (c.whiskerLeft φ.monotone.functor) (g.comp φ) σ).toFunctor =
      (SimplicialThickening.functor φ.uliftMap).comp SSet (P.mixDiagram c g σ).toFunctor := by
  refine functor_ext_values (fun _ => rfl) fun ⟨a⟩ ⟨b⟩ d S => ?_
  suffices ∀ (s t : Fin 2) (hs : g (φ a) = s) (ht : g (φ b) = t),
      P.mixApp (c.whiskerLeft φ.monotone.functor) (g.comp φ) σ S s t hs ht =
        P.mixApp c g σ (a := φ a) (b := φ b) (Chains.push φ.uliftMap S) s t hs ht from
    this _ _ rfl rfl
  intro s t hs ht
  fin_cases s <;> fin_cases t
  · rfl
  · exact congrArg (P.value σ) (mixHom_push c g φ S hs ht)
  · exact absurd (g.monotone (φ.monotone ((S.obj 0).left_le _ (S.obj 0).right : a ≤ b)))
      (by rw [hs, ht]; decide)
  · exact congrArg _ (frameChain_pushHom_push c φ (d := d.unop) S)

/-- Moving the vertices gives the mixed diagram of the restricted simplex. -/
theorem mixDiagram_toFunctor_map {k : ℕ} (α : Fin (k + 1) →o Fin (n + 1))
    (c : ComposableArrows (Frame.{w} k) l) (g : Fin (l + 1) →o Fin 2) :
    (P.mixDiagram c g ((SimplicialThickening.functor α.uliftMap).comp SSet σ)).toFunctor =
      (P.mixDiagram (c ⋙ Frame.map α) g σ).toFunctor := by
  refine functor_ext_values (fun ⟨a⟩ => ?_) fun ⟨a⟩ ⟨b⟩ d S => ?_
  · suffices ∀ s : Fin 2, P.endObj ((SimplicialThickening.functor α.uliftMap).comp SSet σ) s
        (c.obj a) = P.endObj σ s ((c ⋙ Frame.map α).obj a) from this (g a)
    intro s
    fin_cases s <;> rfl
  suffices ∀ (s t : Fin 2) (hs : g a = s) (ht : g b = t)
      (e₀ : P.endObj ((SimplicialThickening.functor α.uliftMap).comp SSet σ) s (c.obj a) =
        P.endObj σ s ((c ⋙ Frame.map α).obj a))
      (e₁ : P.endObj ((SimplicialThickening.functor α.uliftMap).comp SSet σ) t (c.obj b) =
        P.endObj σ t ((c ⋙ Frame.map α).obj b)),
      sCast e₀ e₁ (P.mixApp c g ((SimplicialThickening.functor α.uliftMap).comp SSet σ) S s t
        hs ht) = P.mixApp (c ⋙ Frame.map α) g σ S s t hs ht from
    this _ _ rfl rfl _ _
  intro s t hs ht
  fin_cases s <;> fin_cases t <;> intro e₀ e₁
  · exact congrArg (fun φ => constSimplex φ d) (congrArg P.lift (P.value_map σ α _))
  · exact (P.value_map σ α _).trans (congrArg (P.value σ) (mixHom_map_frame α c S hs ht).symm)
  · exact absurd (g.monotone ((S.obj 0).left_le _ (S.obj 0).right : a ≤ b))
      (by rw [hs, ht]; decide)
  · refine Eq.trans ?_ (congrArg (fun S => (σ.map ⟨⟨α (c.obj a).index⟩⟩
      ⟨⟨α (c.obj b).index⟩⟩).app d S) (frameChain_pushHom_map α c (d := d.unop) S).symm)
    rfl

/-- The homotopy from the powers to the vertices. -/
noncomputable def mix : nerve (Frame.{max u v} n) ⊗ Δ[1] ⟶ SimplicialNerve C where
  app _ := ↾fun q => (P.mixDiagram q.1 (stdSimplex.asOrderHom q.2) σ).toFunctor
  naturality _ _ φ := ConcreteCategory.hom_ext _ _ fun q =>
    P.mixDiagram_toFunctor_push σ q.1 (stdSimplex.asOrderHom q.2) φ.unop.toOrderHom

/-- The homotopies are natural in the simplex. -/
theorem nerveMap_whiskerRight_mix {k : ℕ} (α : Fin (k + 1) →o Fin (n + 1)) :
    nerveMap (Frame.map.{max u v} α) ▷ Δ[1] ≫ P.mix σ =
      P.mix ((SimplicialThickening.functor α.uliftMap).comp SSet σ) :=
  SSet.hom_ext fun _ => ConcreteCategory.hom_ext _ _ fun q =>
    (P.mixDiagram_toFunctor_map σ α q.1 (stdSimplex.asOrderHom q.2)).symm

end Powers

/-- The map of nerves of a functor on frames. -/
def frameNerveMap {C : Type u} [Category.{v} C] (F : Frame.{max u v} n ⥤ C) :
    nerve (Frame.{max u v} n) ⟶ nerve C where
  app _ := ↾fun c => c ⋙ F
  naturality _ _ _ := rfl

namespace Powers

variable {C : Type u} [Category.{v} C] [SimplicialCategory C] (P : Powers C)
  (σ : EnrichedFunctor SSet.{v} (SimplicialThickening (ULift.{v} (Fin (n + 1)))) C)

/-- The homotopy starts at the functor on frames. -/
theorem ι₀_mix : ι₀ ≫ P.mix σ = frameNerveMap (P.frameFunctor σ) ≫ ofNerve C :=
  SSet.hom_ext fun _ => ConcreteCategory.hom_ext _ _ fun _ =>
    functor_ext_values (fun _ => rfl) fun _ _ _ _ => rfl

/-- The homotopy ends at the simplex. -/
theorem ι₁_mix :
    ι₁ ≫ P.mix σ = Frame.toSimplex n ≫
      (SSet.yonedaEquiv.symm (σ : (SimplicialNerve C).obj (op ⦋n⦌)) :
        Δ[n] ⟶ SimplicialNerve C) :=
  SSet.hom_ext fun m => ConcreteCategory.hom_ext _ _
      fun (c : ComposableArrows (Frame.{max u v} n) m.unop.len) => by
    refine functor_ext_values (fun _ => rfl) ?_
    intro a b d S
    exact congrArg (fun S => (σ.map ⟨⟨(c.obj a.down).index⟩⟩ ⟨⟨(c.obj b.down).index⟩⟩).app d S)
      (frameChain_pushHom c (d := d.unop) (a := a.down) (b := b.down) S)

/-- The edge of the homotopy at a frame is the projection at the first vertex. -/
theorem component_mix (x : Frame.{max u v} n) :
    yonedaEquiv (CartesianMonoidalCategory.lift (SSet.const (nerveEquiv.symm x)) (𝟙 Δ[1]) ≫ P.mix σ) =
      (ofNerve C).app (op ⦋1⦌)
        (ComposableArrows.mk₁ (P.proj (σ.obj ⟨⟨x.index⟩⟩) x.len 0)) := by
  let T : EnrichedFunctor SSet.{v} (SimplicialThickening (ULift.{v} (Fin 2))) C :=
    yonedaEquiv (CartesianMonoidalCategory.lift (SSet.const (nerveEquiv.symm x)) (𝟙 Δ[1]) ≫ P.mix σ)
  have hT : (underlying T).map
      (edgePath (⟨0⟩ : ULift.{v} (Fin 2)) ⟨1⟩ (Fin.zero_le (1 : Fin 2))) =
      P.proj (σ.obj ⟨⟨x.index⟩⟩) x.len 0 := by
    rw [underlying_map]
    refine congrArg (homEquiv' _ _).symm ?_
    let r : x ⟶ ⟨⦋0⦌, x.index⟩ :=
      { operator := SimplexCategory.const ⦋0⦌ x.len 0
        path := fun _ => {x.index}
        monotone := fun _ _ _ => le_rfl
        left_mem := fun _ => rfl
        right_mem := fun _ => rfl
        subset_Icc := fun _ _ h => by
          rw [Set.mem_singleton_iff.1 h]
          exact ⟨le_rfl, le_rfl⟩ }
    refine (congrArg (P.value σ) (?_ : _ = r)).trans ?_
    · refine Frame.hom_ext (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun _ => rfl)))
        fun _ => ?_
      refine Set.Subset.antisymm (Set.union_subset subset_rfl ?_) Set.subset_union_left
      rintro _ ⟨_, -, rfl⟩
      rfl
    · refine (congrArg (sComp _) ((congrArg _ (Chains.ext fun _ => Set.ext fun z =>
        ⟨fun h => ULift.down_injective h, fun h => congrArg ULift.down h⟩ :
          frameChain r = Chains.id _ _)).trans (map_app_id σ _ _))).trans (sComp_id _)
  exact (eq_ofOrderFunctor_mk₁ T).trans
    (congrArg (fun f => ofOrderFunctor (C := C) (down.{v} 1 ⋙ ComposableArrows.mk₁ f)) hT)

/-- The diagonals, as a natural transformation. -/
noncomputable def diagTransformation (x : ComposableArrows C n) :
    Frame.indexFunctor.{w} n ⋙ x ⟶ P.frameFunctor (ofOrderFunctor (down.{v} n ⋙ x)) where
  app a := P.diag (x.obj a.index) a.len
  naturality _ _ f := P.diag_naturality x f

/-- The functor from two copies of the frames. -/
noncomputable def diagFunctor (x : ComposableArrows C n) : Fin 2 × Frame.{w} n ⥤ C :=
  Functor.uncurry.obj (ComposableArrows.mk₁ (P.diagTransformation x))

/-- The homotopy given by the diagonals. -/
noncomputable def diagHomotopy (x : ComposableArrows C n) :
    nerve (Frame.{max u v} n) ⊗ Δ[1] ⟶ nerve C where
  app _ := ↾fun q =>
    (SimplexCategory.toCat.map (stdSimplex.objEquiv q.2)).toFunctor.prod' q.1 ⋙ P.diagFunctor x
  naturality _ _ _ := ConcreteCategory.hom_ext _ _ fun _ => rfl

/-- Over an end the diagonal homotopy is one of its two functors. -/
theorem prod'_diagFunctor (x : ComposableArrows C n) {A : Type*} [Category* A] (s : Fin 2)
    (c : A ⥤ Frame.{w} n) :
    Functor.prod' ((Functor.const A).obj s) c ⋙ P.diagFunctor x =
      c ⋙ (ComposableArrows.mk₁ (P.diagTransformation x)).obj s :=
  CategoryTheory.Functor.hext (fun _ => rfl) fun a b f => heq_of_eq (by
    change ((ComposableArrows.mk₁ (P.diagTransformation x)).map (𝟙 s)).app _ ≫ _ = _
    rw [CategoryTheory.Functor.map_id]
    exact Category.id_comp _)

/-- The homotopy starts at the vertices. -/
theorem ι₀_diagHomotopy (x : ComposableArrows C n) :
    ι₀ ≫ P.diagHomotopy x = frameNerveMap (Frame.indexFunctor n ⋙ x) :=
  SSet.hom_ext fun d => ConcreteCategory.hom_ext _ _ 
      fun (c : ComposableArrows _ d.unop.len) => by
    refine Eq.trans (congrArg (fun T => Functor.prod' T c ⋙ P.diagFunctor x) ?_)
      (P.prod'_diagFunctor x 0 c)
    exact CategoryTheory.Functor.ext (fun _ => rfl) fun _ _ _ =>
      Subsingleton.elim (α := (_ : Fin 2) ⟶ _) _ _

/-- The homotopy ends at the powers. -/
theorem ι₁_diagHomotopy (x : ComposableArrows C n) :
    ι₁ ≫ P.diagHomotopy x =
      frameNerveMap (P.frameFunctor (ofOrderFunctor (down.{v} n ⋙ x))) :=
  SSet.hom_ext fun d => ConcreteCategory.hom_ext _ _ 
      fun (c : ComposableArrows _ d.unop.len) => by
    refine Eq.trans (congrArg (fun T => Functor.prod' T c ⋙ P.diagFunctor x) ?_)
      (P.prod'_diagFunctor x 1 c)
    exact CategoryTheory.Functor.ext (fun _ => rfl) fun _ _ _ =>
      Subsingleton.elim (α := (_ : Fin 2) ⟶ _) _ _

/-- The edge of the homotopy at a frame is the diagonal. -/
theorem component_diagHomotopy (x : ComposableArrows C n) (a : Frame.{max u v} n) :
    yonedaEquiv (CartesianMonoidalCategory.lift (SSet.const (nerveEquiv.symm a)) (𝟙 Δ[1]) ≫ P.diagHomotopy x) =
      ComposableArrows.mk₁ (P.diag (x.obj a.index) a.len) := by
  refine ComposableArrows.ext₁ rfl rfl ?_
  change (Functor.uncurry.obj (ComposableArrows.mk₁ (P.diagTransformation x))).map
    (X := ((0 : Fin 2), a)) (Y := ((1 : Fin 2), a))
    (homOfLE (show (0 : Fin 2) ≤ 1 by decide), 𝟙 a) = 𝟙 _ ≫ P.diag _ _ ≫ 𝟙 _
  rw [Category.id_comp, Category.comp_id]
  exact (congrArg (fun z => _ ≫ z) (CategoryTheory.Functor.map_id _ a)).trans (Category.comp_id _)

/-- The diagonal homotopies are natural in the chain. -/
theorem nerveMap_whiskerRight_diagHomotopy {k : ℕ} (α : Fin (k + 1) →o Fin (n + 1))
    (x : ComposableArrows C n) :
    nerveMap (Frame.map.{max u v} α) ▷ Δ[1] ≫ P.diagHomotopy x =
      P.diagHomotopy (x.whiskerLeft α.monotone.functor) := by
  refine SSet.hom_ext fun d => ConcreteCategory.hom_ext _ _ fun q => ?_
  have e : Functor.prod (𝟭 (Fin 2)) (Frame.map.{max u v} α) ⋙ P.diagFunctor x =
      P.diagFunctor.{max u v} (x.whiskerLeft α.monotone.functor) := by
    have hF := (congrArg P.frameFunctor.{max u v}
      (ofOrderFunctor_comp α.uliftMap (down.{v} n ⋙ x))).trans
      (P.frameFunctor_comp (ofOrderFunctor (down.{v} n ⋙ x)) α)
    refine CategoryTheory.Functor.hext (fun ⟨s, a⟩ => ?_) fun ⟨s, a⟩ ⟨t, b⟩ ⟨f₁, f₂⟩ => ?_
    · fin_cases s <;> rfl
    · have h := eq_of_heq (Functor.hcongr_hom hF f₂).symm
      fin_cases s <;> fin_cases t <;>
        first
        | exact absurd (leOfHom f₁ : (1 : Fin 2) ≤ 0) (by decide)
        | skip
      · rfl
      · exact heq_of_eq (congrArg (fun z => P.diag _ _ ≫ z) h)
      · obtain rfl := Subsingleton.elim (α := (1 : Fin 2) ⟶ 1) f₁ (𝟙 _)
        refine heq_of_eq ?_
        refine Eq.trans ?_ ((congrArg (fun z => _ ≫ z) h).trans rfl)
        rfl
  exact congrArg (fun F : Fin 2 × Frame.{max u v} k ⥤ C =>
    (SimplexCategory.toCat.map (stdSimplex.objEquiv q.2)).toFunctor.prod'
      (q.1 : ComposableArrows _ d.unop.len) ⋙ F) e

end Powers

end CoherentNerve
