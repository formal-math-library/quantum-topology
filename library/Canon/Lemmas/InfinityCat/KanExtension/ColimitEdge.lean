import Canon.InfinityCat.CoCartesian
import Canon.Lemmas.InfinityCat.KanExtension.ReflectiveCone

/-!
# Arrows between two colimit cones

Let `p : X ⟶ S` be an inner fibration over a quasicategory and let a map on `K ⋆ [1]` have
colimit cones over `p` at both vertices.  Then its edge between the vertices is coCartesian.  For
a horn with this initial edge, the cones on `K` come from an inner anodyne extension at the faces
that contain the first vertex; the second cone fills the opposite face and the first one the
simplex (compare Lurie, *Higher topos theory*, Proposition 2.4.3.2).

## Main results

* `InfinityCat.NerveCone.IsColimitOver.isCoCartesianEdge`
-/

universe v u

open CategoryTheory Simplicial SSet Opposite
open InfinityCat.Reflective

namespace InfinityCat.NerveCone

variable (K : Type u) [Category.{v} K]

/-- The map of joins given by a monotone map of vertices. -/
abbrev mapVertices {M N : ℕ} (f : Fin (M + 1) →o Fin (N + 1)) :
    Join K (Fin (M + 1)) ⥤ Join K (Fin (N + 1)) :=
  Join.mapPair (𝟭 K) f.monotone.functor

/-- The vertices of `K ⋆ [N]` outside `K`, as a simplex. -/
def rightSimplex (N : ℕ) : (Δ[N] : SSet.{max u v}) ⟶ nerve (Join K (Fin (N + 1))) :=
  SSet.yonedaEquiv.symm (Join.inclRight K (Fin (N + 1)))

/-- The value of the simplex of vertices. -/
theorem rightSimplex_app (N : ℕ) (d : SimplexCategoryᵒᵖ) (s : (Δ[N] : SSet.{max u v}).obj d) :
    (rightSimplex K N).app d s =
      (stdSimplex.asOrderHom s).monotone.functor ⋙ Join.inclRight K (Fin (N + 1)) :=
  rfl

/-- The class of the vertices. -/
def isVertex (r : ℕ) : Join K (Fin (r + 1)) → Prop
  | .left _ => False
  | .right _ => True

/-- The vertex `0` is the reflection of the objects of `K` among the vertices. -/
theorem hasReflections_isVertex (r : ℕ) : HasReflections (isVertex K r) := by
  rintro (k | l) h
  · refine ⟨.right 0, Join.edge k 0, trivial, ?_⟩
    rintro (k' | l) hl g
    · exact hl.elim
    · exact ⟨(Join.inclRight K _).map (homOfLE (Fin.zero_le l)),
        Subsingleton.elim (α := PUnit) _ _,
        fun _ _ ↦ ULift.down_injective (Subsingleton.elim _ _)⟩
  · exact absurd trivial h

variable {K} in
/-- A reflection among the vertices goes to the vertex `0`. -/
theorem eq_zero_of_isReflection {r : ℕ} {e z : Join K (Fin (r + 1))} {f : e ⟶ z}
    (he : ¬ isVertex K r e) (hf : IsReflection (isVertex K r) f) : z = .right 0 := by
  rcases e with k | l
  · rcases z with k' | l
    · exact hf.mem.elim
    · obtain ⟨m, -⟩ := hf.existsUnique (z' := Join.right 0) trivial (Join.edge k 0)
      exact congrArg Join.right (Fin.le_zero_iff.1 (leOfHom m.down))
  · exact absurd trivial he

/-- The chains missing a vertex other than `0`. -/
def outerPart (r : ℕ) : (nerve (Join K (Fin (r + 1)))).Subcomplex where
  obj _ := {x | ∃ l : Fin (r + 1), l ≠ 0 ∧ ∀ i,
    (x : ComposableArrows (Join K (Fin (r + 1))) _).obj i ≠ .right l}
  map _ _ hx := ⟨hx.choose, hx.choose_spec.1, fun _ ↦ hx.choose_spec.2 _⟩

variable {K}

/-- The first two vertices. -/
abbrev firstTwo (n : ℕ) : Fin (1 + 1) →o Fin (n + 2 + 1) :=
  ⟨Fin.castLE (by omega), fun _ _ h ↦ h⟩

/-- Forgetting the vertex `0`. -/
abbrev succVertices (n : ℕ) : Fin (n + 1) →o Fin (n + 1 + 1) :=
  ⟨Fin.succ, Fin.strictMono_succ.monotone⟩

/-- A chain of the join with vertices in the image of a monotone injection comes from the smaller
join. -/
theorem exists_comp_mapVertices_eq {M N d : ℕ} (f : Fin (M + 1) ↪o Fin (N + 1))
    (x : ComposableArrows (Join K (Fin (N + 1))) d)
    (h : ∀ i l, x.obj i = .right l → l ∈ Set.range f) :
    ∃ y : ComposableArrows (Join K (Fin (M + 1))) d, y ⋙ mapVertices K f.toOrderHom = x := by
  have : f.toOrderHom.monotone.functor.Full :=
    ⟨fun g ↦ ⟨homOfLE (f.le_iff_le.1 (leOfHom g)), Subsingleton.elim _ _⟩⟩
  have : f.toOrderHom.monotone.functor.Faithful := ⟨fun _ ↦ Subsingleton.elim _ _⟩
  refine exists_comp_eq _ x fun i ↦ ?_
  rcases hi : x.obj i with k | l
  · exact ⟨.left k, rfl⟩
  · obtain ⟨j, rfl⟩ := h i l hi
    exact ⟨.right j, rfl⟩

/-- Maps of vertices give injective maps of nerves. -/
theorem nerveMap_mapVertices_injective {M N : ℕ} (f : Fin (M + 1) ↪o Fin (N + 1))
    (d : SimplexCategoryᵒᵖ) :
    Function.Injective ((nerveMap (mapVertices K f.toOrderHom)).app d) := by
  have : f.toOrderHom.monotone.functor.Faithful := ⟨fun _ ↦ Subsingleton.elim _ _⟩
  exact nerveMap_app_injective _ (mapPair_obj_injective _ _ (fun _ _ e ↦ e) f.injective) d

/-- The union of the horn and the joins on the first two vertices is closed under inserting the
vertex `0` in the outer part, or in everything. -/
theorem isReflectClosed_firstTwo (n : ℕ) {U T : (nerve (Join K (Fin (n + 2 + 1)))).Subcomplex}
    (hU : U ≤ T) (hleft : Subcomplex.range (nerveMap (mapVertices K (firstTwo n))) ≤ T)
    (hUv : ∀ {d : ℕ} (x : ComposableArrows (Join K (Fin (n + 2 + 1))) d),
      (x : (nerve (Join K (Fin (n + 2 + 1)))) _⦋d⦌) ∈ U.obj (op ⦋d⦌) →
        ∀ i, isVertex K (n + 2) (x.obj i))
    (hUT : ∀ {d : ℕ} (x : ComposableArrows (Join K (Fin (n + 2 + 1))) d),
      (x : (nerve (Join K (Fin (n + 2 + 1)))) _⦋d⦌) ∈ T.obj (op ⦋d⦌) →
        (∀ i, isVertex K (n + 2) (x.obj i)) →
          (x : (nerve (Join K (Fin (n + 2 + 1)))) _⦋d⦌) ∈ U.obj (op ⦋d⦌))
    (hT : ∀ {d : ℕ} (y : ComposableArrows (Join K (Fin (n + 2 + 1))) (d + 1)) (j : Fin (d + 2)),
      y.obj j = .right 0 → (nerve (Join K (Fin (n + 2 + 1)))).δ j y ∈ T.obj (op ⦋d⦌) →
        (y : (nerve (Join K (Fin (n + 2 + 1)))) _⦋d + 1⦌) ∈ T.obj (op ⦋d + 1⦌)) :
    IsReflectClosed (hasReflections_isVertex K (n + 2))
      (Subcomplex.range (nerveMap (mapVertices K (firstTwo n))) ⊔ U) T := by
  have hzero : ∀ {d : ℕ} (y : ComposableArrows (Join K (Fin (n + 2 + 1))) (d + 1))
      (b : Fin (d + 1)), IsReflected (hasReflections_isVertex K (n + 2)) y b →
        y.obj b.succ = .right 0 := by
    intro d y b ⟨hl, e⟩
    exact (congrArg Comma.right e).trans (eq_zero_of_isReflection hl.1
      ((hasReflections_isVertex K (n + 2)).isReflection _ hl.1))
  have hrange : ∀ {d : ℕ} (x : ComposableArrows (Join K (Fin (n + 2 + 1))) d),
      (∀ i l, x.obj i = .right l → l ≤ 1) → (x : (nerve (Join K (Fin (n + 2 + 1)))) _⦋d⦌) ∈
        (Subcomplex.range (nerveMap (mapVertices K (firstTwo n)))).obj (op ⦋d⦌) := fun x h ↦
    exists_comp_mapVertices_eq (Fin.castLEOrderEmb (by omega)) x fun i l hl ↦
      ⟨⟨l, Nat.lt_succ_of_le (h i l hl)⟩, rfl⟩
  exact
  { le := sup_le hleft hU
    mem_of_forall := fun x hx h ↦ Or.inr (hUT x hx h)
    mem_of_last := fun {d} x _ hl ↦ Or.inl (hrange x fun i l hi ↦ by
      have m := x.map (homOfLE (Fin.le_last i))
      rcases hd : x.obj (Fin.last d) with k | l'
      · rw [hi, hd] at m
        exact (Join.false_of_right_to_left m).elim
      · exact absurd (hd ▸ trivial) hl)
    mem_ambient_of_face := fun y b hy hf ↦ hT y b.succ (hzero y b hy) hf
    mem_of_face := fun y b hy hf ↦ by
      rcases hf with hf | hf
      · refine Or.inl (hrange y fun i l hi ↦ ?_)
        rcases Fin.eq_self_or_eq_succAbove b.succ i with rfl | ⟨j, rfl⟩
        · exact (Join.right.inj ((hzero y b hy).symm.trans hi)) ▸ Fin.zero_le _
        · obtain ⟨z, hz⟩ := hf
          have e := Functor.congr_obj hz j
          rcases hj : (z : ComposableArrows (Join K (Fin 2)) _).obj j with k | t
          · exact absurd ((congrArg (mapVertices K (firstTwo n)).obj hj).symm.trans
              (e.trans hi)) nofun
          · obtain rfl : _ = l :=
              Join.right.inj ((congrArg (mapVertices K (firstTwo n)).obj hj).symm.trans
                (e.trans hi))
            exact Nat.lt_succ_iff.1 t.isLt
      · refine absurd ?_ hy.fst.1
        have := hUv _ hf b
        change isVertex K (n + 2) (y.obj (b.succ.succAbove b)) at this
        rwa [Fin.succAbove_of_castSucc_lt _ _ Fin.castSucc_lt_succ] at this }

/-- The horn, as a part of the outer part. -/
theorem rightSimplex_mem_outerPart_iff (n : ℕ) {d : ℕ}
    (s : (Δ[n + 2] : SSet.{max u v}) _⦋d⦌) :
    (rightSimplex K (n + 2)).app (op ⦋d⦌) s ∈ (outerPart K (n + 2)).obj (op ⦋d⦌) ↔
      s ∈ (Λ[n + 2, 0] : (Δ[n + 2] : SSet.{max u v}).Subcomplex).obj (op ⦋d⦌) := by
  rw [mem_horn_iff_notMem_range]
  refine exists_congr fun l ↦ ?_
  rw [exists_prop]
  refine and_congr_right fun _ ↦ ?_
  simp only [Set.mem_range, not_exists]
  exact forall_congr' fun i ↦ not_congr ⟨Join.right.inj, congrArg Join.right⟩

variable {X S : SSet.{max u v}} {p : X ⟶ S}

/-- The simplices of vertices commute with maps of vertices. -/
theorem map_rightSimplex_comp {M N : ℕ} (f : Fin (M + 1) →o Fin (N + 1)) :
    (stdSimplex.{max u v}.map (SimplexCategory.mkHom f : ⦋M⦌ ⟶ ⦋N⦌)) ≫ rightSimplex K N =
      rightSimplex K M ≫ nerveMap (mapVertices K f) := by
  ext d s
  exact CategoryTheory.Functor.hext (fun _ ↦ rfl) fun _ _ _ ↦
    heq_of_eq (ULift.down_injective (Subsingleton.elim _ _))

/-- **An arrow between two colimit cones is coCartesian.** -/
theorem IsColimitOver.isCoCartesianEdge [InnerFibration p] [Quasicategory S]
    (P : nerve (Join K (Fin 2)) ⟶ X) (h₀ : IsColimitOver p (nerveMap (inclZero K 1) ≫ P))
    (h₁ : IsColimitOver p (nerveMap (mapVertices K (succVertices 0)) ≫ P)) :
    IsCoCartesianEdge p (SSet.yonedaEquiv (rightSimplex K 1 ≫ P)) := by
  intro n σ₀ τ hσ he
  let N := n + 2
  let φ := nerveMap (mapVertices K (firstTwo n))
  let ρ := rightSimplex K N
  let ψ : (Λ[N, 0] : SSet.{max u v}) ⟶ nerve (Join K (Fin (N + 1))) := Λ[N, 0].ι ≫ ρ
  have hρ : ∀ d, Function.Injective (ρ.app d) := fun d s t h ↦
    stdSimplex.ext _ _ fun i ↦ Join.right.inj (Functor.congr_obj h i)
  have : Mono ρ :=
    have := fun d ↦ (mono_iff_injective _).2 (hρ d)
    NatTrans.mono_of_mono_app _
  have hφ : ∀ d, Function.Injective (φ.app d) :=
    nerveMap_mapVertices_injective (Fin.castLEOrderEmb (by omega))
  have hright : ∀ {d : ℕ} (x : ComposableArrows (Join K (Fin (N + 1))) d),
      (∀ i, isVertex K N (x.obj i)) → ∃ s, ρ.app (op ⦋d⦌) s = x := by
    intro d x h
    have : ∀ i, ∃ l, x.obj i = .right l := fun i ↦ by
      rcases hi : x.obj i with k | l
      · exact (hi ▸ h i : isVertex K N (.left k)).elim
      · exact ⟨l, rfl⟩
    choose l hl using this
    obtain ⟨y, rfl⟩ := exists_comp_eq (Join.inclRight K (Fin (N + 1))) x fun i ↦
      ⟨l i, (hl i).symm⟩
    exact ⟨stdSimplex.objEquiv.symm (SimplexCategory.mkHom ⟨y.obj, fun _ _ h ↦
      leOfHom (y.map (homOfLE h))⟩), CategoryTheory.Functor.hext (fun _ ↦ rfl) fun _ _ _ ↦
        heq_of_eq (ULift.down_injective (Subsingleton.elim _ _))⟩
  -- the given values agree on the edge between the two vertices
  let two : (Δ[1] : SSet.{max u v}) ⟶ Δ[N] := stdSimplex.map (SimplexCategory.mkHom (firstTwo n))
  have hagree : ∀ (d : ℕ) (x : ComposableArrows (Join K (Fin 2)) d)
      (s : (Δ[N] : SSet.{max u v}) _⦋d⦌), φ.app (op ⦋d⦌) x = ρ.app _ s →
        ∃ t, two.app _ t = s ∧ (rightSimplex K 1).app (op ⦋d⦌) t = x := by
    intro d x s h
    have : ∀ i, ∃ j : Fin 2, x.obj i = .right j := fun i ↦ by
      have e := Functor.congr_obj h i
      rcases hi : x.obj i with k | j
      · exact absurd ((congrArg (mapVertices K (firstTwo n)).obj hi).symm.trans e) nofun
      · exact ⟨j, rfl⟩
    choose j hj using this
    obtain ⟨y, rfl⟩ := exists_comp_eq (Join.inclRight K (Fin 2)) x fun i ↦ ⟨j i, (hj i).symm⟩
    let t : (Δ[1] : SSet.{max u v}) _⦋d⦌ := stdSimplex.objEquiv.symm (SimplexCategory.mkHom
      ⟨y.obj, fun _ _ h ↦ leOfHom (y.map (homOfLE h))⟩)
    have ht : (rightSimplex K 1).app (op ⦋d⦌) t = y ⋙ Join.inclRight K (Fin 2) :=
      CategoryTheory.Functor.hext (fun _ ↦ rfl) fun _ _ _ ↦
        heq_of_eq (ULift.down_injective (Subsingleton.elim _ _))
    refine ⟨t, hρ _ ((congrArg (fun ξ : (Δ[1] : SSet.{max u v}) ⟶ _ ↦ ξ.app (op ⦋d⦌) t)
      (map_rightSimplex_comp (K := K) (firstTwo n))).trans
      ((congrArg (φ.app _) ht).trans h)), ht⟩
  -- the image in the base
  obtain ⟨W, -, hWA, hWB⟩ := exists_lift (T := ⊤) (A := Subcomplex.range ρ) φ (by
      rw [sup_comm]
      exact isReflectClosed_firstTwo n le_top le_top
        (fun x ⟨s, hs⟩ i ↦ hs ▸ trivial) (fun x _ h ↦ hright x h) fun _ _ _ _ ↦ trivial)
    hφ (inv (Subcomplex.toRange ρ) ≫ τ) (P ≫ p) (Limits.terminal.from S) (Limits.terminal.from _)
    (Limits.terminal.hom_ext _ _) (Limits.terminal.hom_ext _ _)
    (fun ⟨⟨d⟩⟩ x ⟨s, hs⟩ ↦ by
      obtain ⟨t, rfl, rfl⟩ := hagree d x s hs.symm
      refine Eq.trans ?_ (congrArg (fun ξ ↦ ξ.app _ (two.app _ t))
        (IsIso.hom_inv_id_assoc (Subcomplex.toRange ρ) τ)).symm |>.trans
          (congrArg ((inv (Subcomplex.toRange ρ) ≫ τ).app _) (Subtype.ext hs))
      have key : two ≫ τ = rightSimplex K 1 ≫ P ≫ p := by
        apply SSet.yonedaEquiv.injective
        have h : p.app _ (σ₀.app _ (hornInitialEdge n)) = τ.app _ (hornInitialEdge n).1 :=
          congrArg (fun ξ : (Λ[N, 0] : SSet.{max u v}) ⟶ S ↦ ξ.app _ (hornInitialEdge n)) hσ
        have e : (hornInitialEdge n).1 = SSet.yonedaEquiv two :=
          stdSimplex.ext _ _ fun i ↦ by fin_cases i <;> rfl
        exact (congrArg (τ.app _) e).symm.trans (h.symm.trans (congrArg (p.app _) he))
      exact (congrArg (fun ξ ↦ ξ.app _ t) key).symm)
  let W' : nerve (Join K (Fin (N + 1))) ⟶ S := Subcomplex.lift (𝟙 _) le_top ≫ W
  -- the outer part
  let T := outerPart K N
  have hψ : Subcomplex.range ψ ≤ T := by
    rintro ⟨⟨d⟩⟩ _ ⟨s, rfl⟩
    exact (rightSimplex_mem_outerPart_iff n s.1).2 s.2
  have htwo : Subcomplex.range φ ≤ T := by
    rintro ⟨⟨d⟩⟩ _ ⟨x, rfl⟩
    refine ⟨Fin.last N, by simp [N, Fin.ext_iff], fun i e ↦ ?_⟩
    have key : ∀ a, (mapVertices K (firstTwo n)).obj a ≠ .right (Fin.last N) := by
      rintro (k | j) h
      · exact nomatch h
      · have h' : (j : ℕ) = N := congrArg Fin.val (Join.right.inj h)
        have := j.isLt
        simp only [N] at h'
        omega
    exact key _ e
  have : Mono ψ := mono_comp _ _
  obtain ⟨g, hgw, hgA, hgB⟩ := exists_lift (T := T) (A := Subcomplex.range ψ) φ (by
      rw [sup_comm]
      exact isReflectClosed_firstTwo n hψ htwo
        (fun x ⟨s, hs⟩ i ↦ hs ▸ trivial)
        (fun x hx h ↦ by
          obtain ⟨s, rfl⟩ := hright x h
          exact ⟨⟨s, (rightSimplex_mem_outerPart_iff n s).1 hx⟩, rfl⟩)
        fun y j hj ⟨l, hl0, hl⟩ ↦ ⟨l, hl0, fun i ↦ by
          rcases Fin.eq_self_or_eq_succAbove j i with rfl | ⟨i, rfl⟩
          · rw [hj]; exact fun e ↦ hl0 (Join.right.inj e).symm
          · exact hl i⟩)
    hφ (inv (Subcomplex.toRange ψ) ≫ σ₀) P p (T.ι ≫ W')
    (by
      rw [← cancel_epi (Subcomplex.toRange ψ)]
      refine (Category.assoc _ _ _).symm.trans ?_
      rw [IsIso.hom_inv_id_assoc, hσ]
      exact ((congrArg (Λ[N, 0].ι ≫ ·) (IsIso.hom_inv_id_assoc (Subcomplex.toRange ρ) τ).symm).trans
        (congrArg (Λ[N, 0].ι ≫ Subcomplex.toRange ρ ≫ ·) hWA.symm)).trans rfl)
    (hWB.symm.trans rfl)
    (fun ⟨⟨d⟩⟩ x ⟨s, hs⟩ ↦ by
      obtain ⟨t, ht, rfl⟩ := hagree d x s.1 hs.symm
      refine Eq.trans ?_ ((congrArg (fun ξ ↦ ξ.app _ s)
        (IsIso.hom_inv_id_assoc (Subcomplex.toRange ψ) σ₀)).symm.trans
          (congrArg ((inv (Subcomplex.toRange ψ) ≫ σ₀).app _) (Subtype.ext hs)))
      have key : rightSimplex K 1 ≫ P = SSet.yonedaEquiv.symm (hornInitialEdge n) ≫ σ₀ := by
        apply SSet.yonedaEquiv.injective
        rw [SSet.yonedaEquiv_symm_comp, Equiv.apply_symm_apply, he]
      refine (congrArg (fun ξ ↦ ξ.app _ t) key).trans (congrArg (σ₀.app _) ?_)
      refine Subtype.ext (Eq.trans ?_ ht)
      exact stdSimplex.ext _ _ fun i ↦ by
        change stdSimplex.asOrderHom (stdSimplex.edge.{max u v} (n + 2) 0 1 (Fin.zero_le _))
          (stdSimplex.asOrderHom t i) = firstTwo n (stdSimplex.asOrderHom t i)
        generalize stdSimplex.asOrderHom t i = b
        fin_cases b <;> rfl)
  have hgφ : ∀ {d} x (hx : φ.app d x ∈ T.obj d), g.app d ⟨_, hx⟩ = P.app d x := fun {d} x _ ↦
    congrArg (fun ξ ↦ ξ.app d x) hgB
  -- the face opposite to the vertex `0`
  let η := nerveMap (mapVertices K (succVertices (n + 1)))
  have hη : ∀ d, Function.Injective (η.app d) :=
    nerveMap_mapVertices_injective ⟨⟨Fin.succ, Fin.succ_injective _⟩, Fin.succ_le_succ_iff⟩
  have hrim : ∀ {d : ℕ} (y : (nerve (Join K (Fin (n + 2)))) _⦋d⦌),
      η.app _ y ∈ T.obj _ ↔ y ∈ (rim K (n + 1)).obj _ := fun {d} y ↦ by
    constructor
    · rintro ⟨l, hl0, hl⟩
      obtain ⟨l, rfl⟩ := Fin.exists_succ_eq.2 hl0
      exact ⟨l, fun i e ↦ hl i (congrArg (mapVertices K (succVertices (n + 1))).obj e)⟩
    · rintro ⟨l, hl⟩
      refine ⟨l.succ, Fin.succ_ne_zero _, fun i e ↦ hl i ?_⟩
      change (mapVertices K (succVertices (n + 1))).obj ((y : ComposableArrows _ d).obj i) = _ at e
      rcases hi : (y : ComposableArrows (Join K (Fin (n + 2))) d).obj i with k | j
      · rw [hi] at e; exact nomatch e
      · rw [hi] at e
        exact congrArg Join.right (Fin.succ_injective _ (Join.right.inj e))
  have hfunctor₁ : inclZero K (n + 1) ⋙ mapVertices K (succVertices (n + 1)) =
      mapVertices K (succVertices 0) ⋙ mapVertices K (firstTwo n) := by
    refine CategoryTheory.Functor.hext (fun b ↦ ?_) fun b c f ↦ ?_
    · rcases b with k | j
      · rfl
      · obtain rfl : j = 0 := Subsingleton.elim (α := Fin 1) _ _
        rfl
    · cases f with
      | left => rfl
      | right b c f =>
        obtain rfl : b = 0 := Subsingleton.elim (α := Fin 1) _ _
        obtain rfl : c = 0 := Subsingleton.elim (α := Fin 1) _ _
        rfl
      | edge c d =>
        obtain rfl : d = 0 := Subsingleton.elim (α := Fin 1) _ _
        rfl
  have hfunctor₀ : inclZero K (n + 2) = inclZero K 1 ⋙ mapVertices K (firstTwo n) := by
    refine CategoryTheory.Functor.hext (fun b ↦ by rcases b with k | j <;> rfl) fun b c f ↦ ?_
    cases f <;> rfl
  let f₁ : (rim K (n + 1) : SSet.{max u v}) ⟶ X :=
    Subcomplex.lift ((rim K (n + 1)).ι ≫ η)
      (by rintro ⟨⟨d⟩⟩ _ ⟨y, rfl⟩; exact (hrim y.1).2 y.2) ≫ g
  obtain ⟨G₁, hG₁, hG₁w⟩ := h₁ n f₁ (η ≫ W') (by rw [Category.assoc, hgw]; rfl) (by
    ext d y
    let a := (nerveMap (mapVertices K (succVertices 0))).app d y
    have e : η.app d ((nerveMap (inclZero K (n + 1))).app d y) = φ.app d a :=
      congrArg (fun F : Join K (Fin 1) ⥤ Join K (Fin (n + 2 + 1)) ↦ (nerveMap F).app d y)
        hfunctor₁
    exact (congrArg (g.app d)
      (Subtype.ext e : _ = (⟨_, htwo d ⟨a, rfl⟩⟩ : (T : SSet.{max u v}).obj d))).trans
      (hgφ a _))
  -- the rim of the first cone
  obtain ⟨f₀, hf₀T, hf₀η, hf₀w⟩ := exists_glue_family T (fun _ : PUnit.{1} ↦ η) g (fun _ ↦ G₁) p
    W' hgw (fun _ ↦ hG₁w)
    (fun _ ⟨⟨d⟩⟩ y hy ↦ (congrArg (fun ξ ↦ ξ.app _ ⟨y, (hrim y).1 hy⟩) hG₁).trans rfl)
    (fun _ _ d y y' _ h ↦ by rw [hη d h])
  have hle : rim K N ≤ T ⊔ ⨆ _ : PUnit.{1}, Subcomplex.range η := by
    rintro ⟨⟨d⟩⟩ x ⟨l, hl⟩
    rcases eq_or_ne l 0 with rfl | hl0
    · refine Or.inr (le_iSup (fun _ : PUnit.{1} ↦ Subcomplex.range η) ⟨⟩ _ ?_)
      exact exists_comp_mapVertices_eq ⟨⟨Fin.succ, Fin.succ_injective _⟩, Fin.succ_le_succ_iff⟩
        x fun i j hj ↦ Fin.exists_succ_eq.2 fun e ↦ hl i (e ▸ hj)
    · exact Or.inl ⟨l, hl0, hl⟩
  obtain ⟨G, hG, hGw⟩ := h₀ (n + 1) (Subcomplex.homOfLE hle ≫ f₀) W'
    (by rw [Category.assoc, hf₀w]; rfl) (by
    ext d y
    let a := (nerveMap (inclZero K 1)).app d y
    have e : (nerveMap (inclZero K (n + 2))).app d y = φ.app d a :=
      congrArg (fun F : Join K (Fin 1) ⥤ Join K (Fin (n + 2 + 1)) ↦ (nerveMap F).app d y)
        hfunctor₀
    refine ((congrArg (f₀.app d) (Subtype.ext e : _ = (⟨_, Or.inl (htwo d ⟨a, rfl⟩)⟩ :
      ((T ⊔ ⨆ _ : PUnit.{1}, Subcomplex.range η : Subcomplex _) : SSet.{max u v}).obj d))).trans
        ((congrArg (fun ξ ↦ ξ.app d ⟨_, htwo d ⟨a, rfl⟩⟩) hf₀T).trans (hgφ a _))).trans rfl)
  refine ⟨ρ ≫ G, ?_, ?_⟩
  · ext ⟨⟨d⟩⟩ s
    have hs := (rightSimplex_mem_outerPart_iff (K := K) n s.1).2 s.2
    obtain ⟨l, -, hl⟩ := hs
    refine ((congrArg (fun ξ ↦ ξ.app _ ⟨ψ.app _ s, ⟨l, hl⟩⟩) hG).trans
      (congrArg (fun ξ ↦ ξ.app _ ⟨ψ.app _ s, hψ _ ⟨s, rfl⟩⟩) hf₀T)).trans ?_
    exact (congrArg (fun ξ ↦ ξ.app _ ((Subcomplex.toRange ψ).app _ s)) hgA).trans
      (congrArg (fun ξ ↦ ξ.app _ s) (IsIso.hom_inv_id_assoc (Subcomplex.toRange ψ) σ₀))
  · rw [Category.assoc, hGw]
    exact (congrArg (Subcomplex.toRange ρ ≫ ·) hWA).trans (IsIso.hom_inv_id_assoc _ τ)

end InfinityCat.NerveCone
