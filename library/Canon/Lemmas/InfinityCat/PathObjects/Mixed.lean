import Canon.Lemmas.InfinityCat.PathObjectLocalization.Comparison
import Canon.Lemmas.InfinityCat.PathObjects.Basic

/-!
# The homotopy from path objects to vertices

Let `σ` be a simplex of the coherent nerve of a simplicial category with functorial path objects.
The path objects at the vertices of `σ` and the vertices themselves form mixed coherent diagrams, as
for powers.  They form a homotopy, on the nerve of frames, from the functor on frames of `σ`, read
in the coherent nerve, to the composite of the projection with `σ`.  Its edge at a frame is a
projection of a path object.

## Main definitions

* `CoherentNerve.PathObjects.mix`, with `ι₀_mix`, `ι₁_mix`, `component_mix` and its naturality.
-/

universe w v u

open CategoryTheory Simplicial SimplicialCategory MonoidalCategory CartesianMonoidalCategory
  Opposite InfinityCat SSet

namespace CoherentNerve

namespace PathObjects

variable {n l : ℕ} {C : Type u} [Category.{v} C] [SimplicialCategory C] (P : PathObjects C)
  (σ : EnrichedFunctor SSet.{v} (SimplicialThickening (ULift.{v} (Fin (n + 1)))) C)

/-- The object at an end: the path object or the vertex. -/
noncomputable def endObj (s : Fin 2) (x : Frame.{w} n) : C :=
  match s with
  | 0 => (P.frameFunctor σ).obj x
  | 1 => σ.obj ⟨⟨x.index⟩⟩

section

variable (c : ComposableArrows (Frame.{w} n) l) (g : Fin (l + 1) →o Fin 2)

/-- The value of the mixed diagram on paths, for given ends. -/
noncomputable def mixApp {a b : Fin (l + 1)} {d : SimplexCategoryᵒᵖ}
    (S : (Chains (ULift.up.{v} a) (ULift.up b)).obj d) (s t : Fin 2) (hs : g a = s)
    (ht : g b = t) : (sHom (P.endObj σ s (c.obj a)) (P.endObj σ t (c.obj b))).obj d :=
  match s, t, hs, ht with
  | 0, 0, _, _ => constSimplex ((P.frameFunctor σ).map
      (c.map (homOfLE ((S.obj 0).left_le _ (S.obj 0).right : a ≤ b)))) d
  | 0, 1, hs, ht => P.value σ (mixHom c S hs ht)
  | 1, 0, hs, ht => absurd
      (g.monotone ((S.obj 0).left_le _ (S.obj 0).right : a ≤ b)) (by rw [hs, ht]; decide)
  | 1, 1, _, _ => (σ.map ⟨⟨(c.obj a).index⟩⟩ ⟨⟨(c.obj b).index⟩⟩).app d
      (frameChain (pushHom c S))

/-- The values commute with the simplicial operators. -/
theorem mixApp_map {a b : Fin (l + 1)} {d d' : SimplexCategoryᵒᵖ} (θ : d ⟶ d')
    (S : (Chains (ULift.up.{v} a) (ULift.up b)).obj d) (s t : Fin 2) (hs : g a = s)
    (ht : g b = t) :
    P.mixApp σ c g ((Chains _ _).map θ S) s t hs ht =
      (sHom _ _).map θ (P.mixApp σ c g S s t hs ht) := by
  fin_cases s <;> fin_cases t
  · exact (map_constSimplex _ θ).symm
  · change P.value σ (mixHom c ((Chains _ _).map θ S) hs ht) =
      (sHom _ _).map θ (P.value σ (mixHom c S hs ht))
    rw [mixHom_map, value_comp_eq]
    refine (congrArg (sComp _) ((congrArg _ (Chains.ext fun _ => Set.ext fun z =>
      ⟨fun h => ULift.down_injective h, fun h => congrArg ULift.down h⟩ :
        frameChain (restrictHom (c.obj b).index θ) = Chains.id _ _)).trans
      (map_app_id σ _ _))).trans (sComp_id _)
  · exact absurd
      (g.monotone ((S.obj 0).left_le _ (S.obj 0).right : a ≤ b)) (by rw [hs, ht]; decide)
  · exact NatTrans.naturality_apply (σ.map ⟨⟨(c.obj a).index⟩⟩ ⟨⟨(c.obj b).index⟩⟩) θ
      (frameChain (pushHom c S))

/-- The values preserve identities. -/
theorem mixApp_id (a : Fin (l + 1)) (d : SimplexCategoryᵒᵖ) (s : Fin 2) (hs : g a = s) :
    P.mixApp σ c g (Chains.id (ULift.up.{v} a) d) s s hs hs = sId (P.endObj σ s (c.obj a)) d := by
  fin_cases s
  · refine (congrArg (fun φ => constSimplex φ d) ?_).trans
      (constSimplex_id ((P.frameFunctor σ).obj (c.obj a)) d)
    exact (congrArg (P.frameFunctor σ).map (c.map_id a)).trans ((P.frameFunctor σ).map_id _)
  · exact (congrArg _ (frameChain_pushHom_id c a d)).trans (map_app_id σ _ _)

/-- The values preserve composition. -/
theorem mixApp_comp {a m b : Fin (l + 1)} {d : SimplexCategoryᵒᵖ}
    (S : (Chains (ULift.up.{v} a) (ULift.up m)).obj d)
    (T : (Chains (ULift.up.{v} m) (ULift.up b)).obj d) (r s t : Fin 2) (hr : g a = r)
    (hs : g m = s) (ht : g b = t) :
    P.mixApp σ c g (Chains.comp S T) r t hr ht =
      sComp (P.mixApp σ c g S r s hr hs) (P.mixApp σ c g T s t hs ht) := by
  have ham : a ≤ m := (S.obj 0).left_le _ (S.obj 0).right
  have hmb : m ≤ b := (T.obj 0).left_le _ (T.obj 0).right
  have h₁ := g.monotone ham
  have h₂ := g.monotone hmb
  rw [hr, hs] at h₁
  rw [hs, ht] at h₂
  fin_cases r <;> fin_cases s <;> fin_cases t <;>
    first
    | exact absurd h₁ (by decide)
    | exact absurd h₂ (by decide)
    | skip
  · refine Eq.trans ?_ (sHomComp_constSimplex _ _ _).symm
    refine congrArg (fun φ => constSimplex φ d) ?_
    exact (congrArg (P.frameFunctor σ).map
      ((congrArg c.map rfl).trans (c.map_comp (homOfLE ham) (homOfLE hmb)))).trans
      ((P.frameFunctor σ).map_comp _ _)
  · change P.value σ (mixHom c (Chains.comp S T) hr ht) =
      sComp (constSimplex ((P.frameFunctor σ).map (c.map (homOfLE ham))) d)
        (P.value σ (mixHom c T hs ht))
    rw [mixHom_comp_zero c S T hr hs ht ham, value_comp]
  · change P.value σ (mixHom c (Chains.comp S T) hr ht) =
      sComp (P.value σ (mixHom c S hr hs)) _
    rw [mixHom_comp_one c S T hr hs ht, value_comp_eq]
    refine congrArg (fun z => sComp z _) ?_
    exact Functor.map_id_apply _ _ _
  · exact (congrArg _ (frameChain_pushHom_comp c (d := d.unop) S T)).trans (map_app_comp σ _ _)

/-- The mixed diagram. -/
noncomputable def mixDiagram :
    Diagram fun a : ULift.{v} (Fin (l + 1)) => P.endObj σ (g a.down) (c.obj a.down) where
  app a b _ S := P.mixApp σ c g (a := a.down) (b := b.down) S (g a.down) (g b.down) rfl rfl
  app_map a b _ _ θ S := P.mixApp_map σ c g θ (a := a.down) (b := b.down) S _ _ rfl rfl
  app_id a _ := P.mixApp_id σ c g a.down _ _ rfl
  app_comp a m b _ S T :=
    P.mixApp_comp σ c g (a := a.down) (m := m.down) (b := b.down) S T _ _ _ rfl rfl rfl

/-- Pulling the chain back pulls the mixed diagram back. -/
theorem mixDiagram_toFunctor_push {l' : ℕ} (φ : Fin (l' + 1) →o Fin (l + 1)) :
    (P.mixDiagram σ (c.whiskerLeft φ.monotone.functor) (g.comp φ)).toFunctor =
      (SimplicialThickening.functor φ.uliftMap).comp SSet (P.mixDiagram σ c g).toFunctor := by
  refine functor_ext_values (fun _ => rfl) fun ⟨a⟩ ⟨b⟩ d S => ?_
  suffices ∀ (s t : Fin 2) (hs : g (φ a) = s) (ht : g (φ b) = t),
      P.mixApp σ (c.whiskerLeft φ.monotone.functor) (g.comp φ) S s t hs ht =
        P.mixApp σ c g (a := φ a) (b := φ b) (Chains.push φ.uliftMap S) s t hs ht from
    this _ _ rfl rfl
  intro s t hs ht
  fin_cases s <;> fin_cases t
  · rfl
  · exact congrArg (P.value σ) (mixHom_push c g φ S hs ht)
  · exact absurd (g.monotone (φ.monotone ((S.obj 0).left_le _ (S.obj 0).right : a ≤ b)))
      (by rw [hs, ht]; decide)
  · exact congrArg _ (frameChain_pushHom_push c φ (d := d.unop) S)

end

/-- Moving the vertices gives the mixed diagram of the restricted simplex. -/
theorem mixDiagram_toFunctor_map {k : ℕ} (α : Fin (k + 1) →o Fin (n + 1))
    (c : ComposableArrows (Frame.{w} k) l) (g : Fin (l + 1) →o Fin 2) :
    (P.mixDiagram ((SimplicialThickening.functor α.uliftMap).comp SSet σ) c g).toFunctor =
      (P.mixDiagram σ (c ⋙ Frame.map α) g).toFunctor := by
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
      sCast e₀ e₁ (P.mixApp ((SimplicialThickening.functor α.uliftMap).comp SSet σ) c g S s t
        hs ht) = P.mixApp σ (c ⋙ Frame.map α) g S s t hs ht from
    this _ _ rfl rfl _ _
  intro s t hs ht
  fin_cases s <;> fin_cases t <;> intro e₀ e₁
  · have h := eq_of_heq (Functor.hcongr_hom (P.frameFunctor_comp σ α)
      (c.map (homOfLE ((S.obj 0).left_le _ (S.obj 0).right : a ≤ b))))
    exact congrArg (fun φ => constSimplex φ d) h
  · exact (P.value_map σ α _).trans (congrArg (P.value σ) (mixHom_map_frame α c S hs ht).symm)
  · exact absurd (g.monotone ((S.obj 0).left_le _ (S.obj 0).right : a ≤ b))
      (by rw [hs, ht]; decide)
  · refine Eq.trans ?_ (congrArg (fun S => (σ.map ⟨⟨α (c.obj a).index⟩⟩
      ⟨⟨α (c.obj b).index⟩⟩).app d S) (frameChain_pushHom_map α c (d := d.unop) S).symm)
    rfl

/-- The homotopy from the path objects to the vertices. -/
noncomputable def mix : nerve (Frame.{max u v} n) ⊗ Δ[1] ⟶ SimplicialNerve C where
  app _ := ↾fun q => (P.mixDiagram σ q.1 (stdSimplex.asOrderHom q.2)).toFunctor
  naturality _ _ φ := ConcreteCategory.hom_ext _ _ fun q =>
    P.mixDiagram_toFunctor_push σ q.1 (stdSimplex.asOrderHom q.2) φ.unop.toOrderHom

/-- The homotopies are natural in the simplex. -/
theorem nerveMap_whiskerRight_mix {k : ℕ} (α : Fin (k + 1) →o Fin (n + 1)) :
    nerveMap (Frame.map.{max u v} α) ▷ Δ[1] ≫ P.mix σ =
      P.mix ((SimplicialThickening.functor α.uliftMap).comp SSet σ) :=
  SSet.hom_ext fun _ => ConcreteCategory.hom_ext _ _ fun q =>
    (P.mixDiagram_toFunctor_map σ α q.1 (stdSimplex.asOrderHom q.2)).symm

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
    yonedaEquiv (lift (SSet.const (nerveEquiv.symm x)) (𝟙 Δ[1]) ≫ P.mix σ) =
      (ofNerve C).app (op ⦋1⦌)
        (ComposableArrows.mk₁ (P.proj (σ.obj ⟨⟨x.index⟩⟩) x.len 0)) := by
  let T : EnrichedFunctor SSet.{v} (SimplicialThickening (ULift.{v} (Fin 2))) C :=
    yonedaEquiv (lift (SSet.const (nerveEquiv.symm x)) (𝟙 Δ[1]) ≫ P.mix σ)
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

end PathObjects

end CoherentNerve
