import Canon.Lemmas.InfinityCat.NerveSubcomplex
import Canon.Lemmas.InfinityCat.Segal.StarSegal
import Canon.Lemmas.LanglandsSpectral.HK.Family.SplitMoves

/-!
# The branches of the parts below a level

Let `k` be a level of a chain of operators.  A point over a part of level at most `k` has a branch
for every position at `k` that the part passes through, from the point to its image under the lift
of the move to the piece there.  These branches form a map out of a part of the product with the
star on the positions at `k`.

## Main definitions and results

* `LanglandsSpectral.branchPart`, `LanglandsSpectral.branchMap`
* `LanglandsSpectral.branchMap_mem_splitRegion`
* `LanglandsSpectral.starEmbedding`
-/

universe w

open CategoryTheory SSet Simplicial Opposite MonoidalCategory CartesianMonoidalCategory Limits
  InfinityCat

noncomputable section

namespace LanglandsSpectral

section Star

variable {j N : ℕ}

/-- The inclusion of some of the rays of a star. -/
def starFunctor (e : Fin j → Fin N) :
    WidePushoutShape (ULift.{w} (Fin j)) ⥤ WidePushoutShape (ULift.{w} (Fin N)) :=
  WidePushoutShape.wideSpan none
    (fun i => some (ULift.up (e i.down)))
    fun i => WidePushoutShape.Hom.init (ULift.up (e i.down))

/-- The inclusion of some of the rays of a star, as a map of simplicial sets. -/
def starEmbedding (e : Fin j → Fin N) : Star.{w} j ⟶ Star.{w} N :=
  nerveMap (starFunctor.{w} e)

instance faithful_starFunctor (e : Fin j → Fin N) : (starFunctor.{w} e).Faithful :=
  ⟨fun _ => Subsingleton.elim _ _⟩

/-- Distinct rays stay distinct. -/
theorem starEmbedding_app_injective {e : Fin j → Fin N} (he : Function.Injective e)
    (d : SimplexCategoryᵒᵖ) : Function.Injective ((starEmbedding.{w} e).app d) := by
  refine nerveMap_app_injective _ ?_ d
  rintro (_ | a) (_ | b) h
  · rfl
  · exact absurd (show (none : Option (ULift.{w} (Fin N))) = some (ULift.up (e b.down)) from h)
      nofun
  · exact absurd (show (some (ULift.up (e a.down)) : Option (ULift.{w} (Fin N))) = none from h)
      nofun
  · exact congrArg some (ULift.ext _ _ (he (congrArg ULift.down (Option.some.inj
      (show (some (ULift.up (e a.down)) : Option (ULift.{w} (Fin N))) = some (ULift.up (e b.down))
        from h)))))

/-- The vertices of an included simplex. -/
theorem vertexAt_starEmbedding (e : Fin j → Fin N) {d : SimplexCategoryᵒᵖ}
    (s : (Star.{w} j).obj d) (i : Fin (d.unop.len + 1)) :
    Star.vertexAt ((starEmbedding e).app d s) i =
      (Star.vertexAt s i).map fun b => ULift.up (e b.down) := by
  change (starFunctor e).obj (Star.vertexAt s i) = _
  rcases Star.vertexAt s i with _ | b <;> rfl

/-- An included ray is a ray. -/
theorem starEmbedding_ray (e : Fin j → Fin N) (i : Fin j) {d : SimplexCategoryᵒᵖ}
    (t : (Δ[1] : SSet.{w}).obj d) :
    (starEmbedding e).app d ((Star.ray i).app d t) = (Star.ray (e i)).app d t :=
  Star.simplex_ext fun l => by
    refine (vertexAt_starEmbedding e _ l).trans ?_
    change (if stdSimplex.asOrderHom t l = 0 then none else some ⟨i⟩ :
        Option (ULift.{w} (Fin j))).map _ =
      if stdSimplex.asOrderHom t l = 0 then none else some (ULift.up (e i))
    split_ifs <;> rfl

/-- The included centre is the centre. -/
theorem starEmbedding_centre (e : Fin j → Fin N) :
    (starEmbedding.{w} e).app _ (Star.centre j) = Star.centre N :=
  Star.simplex_ext fun l => (vertexAt_starEmbedding e _ l).trans rfl

/-- An included leaf is a leaf. -/
theorem starEmbedding_leaf (e : Fin j → Fin N) (i : Fin j) :
    (starEmbedding.{w} e).app _ (Star.leaf i) = Star.leaf (e i) :=
  Star.simplex_ext fun l => (vertexAt_starEmbedding e _ l).trans rfl

end Star

variable {O : Type w} [Category.{0} O] {π : O ⥤ FinPtd.{w}} {n : ℕ} {σ : ComposableArrows O n}
variable {B' C : SSet.{w}} (q : C ⟶ nerve (SubOperation π σ) ⊗ B') (k : Fin (n + 1))

/-- The parts of level at most `k`. -/
def lowParts : Set (SubOperation π σ) :=
  {x | x.level ≤ k}

/-- The points over the parts of level at most `k`. -/
abbrev lowPoints : SSet.{w} :=
  (pointsOverParts q (lowParts k) : SSet.{w})

/-- The simplices of the star on the positions at `k` over the points whose branches exist. -/
def branchPart : (lowPoints q k ⊗ Star.{w} (π.obj (σ.obj k)).card).Subcomplex where
  obj d := {x | ∀ i b, Star.vertexAt x.2 i = some ⟨b⟩ →
    (q.app d x.1.1).1.obj i ∈ throughPosition b}
  map {d d'} θ x hx i b h := by
    change (q.app d' (C.map θ x.1.1)).1.obj i ∈ _
    rw [obj_map]
    exact hx _ b h

/-- The points with branches. -/
abbrev branches : SSet.{w} :=
  (branchPart q k : SSet.{w})

variable {q k}

/-- A point with a branch at `b` lies over the parts through `b`. -/
theorem mem_pointsOverParts_of_last {d : SimplexCategoryᵒᵖ} (x : (branches q k).obj d)
    {b : Fin (π.obj (σ.obj k)).card}
    (h : Star.vertexAt x.1.2 (Fin.last _) = some ⟨b⟩) :
    x.1.1.1 ∈ (pointsOverParts q (throughPosition b)).obj d := fun i =>
  mem_throughPosition_of_hom ((q.app d x.1.1.1).1.map (homOfLE (Fin.le_last i))) (x.2 _ b h)

section Map

variable (H : ∀ b : Fin (π.obj (σ.obj k)).card,
  (pointsOverParts q (throughPosition b) : SSet.{w}) ⊗ Δ[1] ⟶ C)
  (hH : ∀ b, IsMoveLift q isMove_throughMap (H b))

open scoped Classical in
/-- The value of the branches at a simplex, chosen by its last vertex. -/
def branchValue {d : SimplexCategoryᵒᵖ} (x : (branches q k).obj d) : C.obj d :=
  if h : ∃ b, Star.vertexAt x.1.2 (Fin.last _) = some ⟨b⟩ then
    (H h.choose).app d (⟨x.1.1.1, mem_pointsOverParts_of_last x h.choose_spec⟩,
      (Star.level _).app d x.1.2)
  else x.1.1.1

include hH

/-- The value of the branches on a ray. -/
theorem branchValue_eq {d : SimplexCategoryᵒᵖ} (x : (branches q k).obj d)
    {b : Fin (π.obj (σ.obj k)).card} (hz : x.1.1.1 ∈ (pointsOverParts q (throughPosition b)).obj d)
    (hx : Star.vertexAt x.1.2 (Fin.last _) = none ∨
      Star.vertexAt x.1.2 (Fin.last _) = some ⟨b⟩) :
    branchValue H x = (H b).app d (⟨x.1.1.1, hz⟩, (Star.level _).app d x.1.2) := by
  rcases hx with hx | hx
  · rw [branchValue, dif_neg (by rw [hx]; exact fun ⟨_, h⟩ => absurd h nofun)]
    refine ((hH b).app_zero (⟨x.1.1.1, hz⟩, (Star.level _).app d x.1.2) fun i => ?_).symm
    change Option.elim (Star.vertexAt x.1.2 i) (0 : Fin 2) (fun _ => 1) = 0
    rw [Star.vertexAt_eq_none x.1.2 (Fin.le_last i) hx]
    rfl
  · have h : ∃ b, Star.vertexAt x.1.2 (Fin.last _) = some ⟨b⟩ := ⟨b, hx⟩
    obtain rfl : b = h.choose := congrArg ULift.down (Option.some.inj (hx.symm.trans h.choose_spec))
    rw [branchValue, dif_pos h]

omit hH in
/-- The value of the branches at the centre. -/
theorem branchValue_of_none {d : SimplexCategoryᵒᵖ} (x : (branches q k).obj d)
    (hx : Star.vertexAt x.1.2 (Fin.last _) = none) : branchValue H x = x.1.1.1 := by
  rw [branchValue, dif_neg (by rw [hx]; exact fun ⟨_, h⟩ => absurd h nofun)]

/-- The branches as a map to the points. -/
def branchMap : branches q k ⟶ C where
  app d := ↾(branchValue H)
  naturality d d' θ := ConcreteCategory.hom_ext _ _ fun x => by
    change branchValue H ((branches q k).map θ x) = C.map θ (branchValue H x)
    rcases hx : Star.vertexAt x.1.2 (Fin.last _) with _ | ⟨⟨b⟩⟩
    · rw [branchValue_of_none H x hx, branchValue_of_none H _ ?_]
      · rfl
      · exact Star.vertexAt_eq_none x.1.2 (Fin.le_last _) hx
    · have hz := mem_pointsOverParts_of_last x hx
      rw [branchValue_eq H hH x hz (Or.inr hx),
        branchValue_eq H hH ((branches q k).map θ x)
          ((pointsOverParts q (throughPosition b)).map θ hz) ?_]
      · refine Eq.trans ?_ (NatTrans.naturality_apply (H b) θ _)
        exact congrArg (fun t => (H b).app d' (⟨C.map θ x.1.1.1, _⟩, t))
          (NatTrans.naturality_apply (Star.level _) θ x.1.2)
      · change Star.vertexAt x.1.2 _ = none ∨ Star.vertexAt x.1.2 _ = some ⟨b⟩
        rcases hi : Star.vertexAt x.1.2 (θ.unop.toOrderHom (Fin.last _)) with _ | i
        · exact Or.inl hi
        · refine Or.inr (hi.trans ?_)
          have f : Star.vertexAt x.1.2 (θ.unop.toOrderHom (Fin.last _)) ⟶
              Star.vertexAt x.1.2 (Fin.last _) :=
            (x.1.2 : ComposableArrows _ _).map (homOfLE (Fin.le_last _))
          rw [hi] at f
          exact (Star.eq_some_of_hom f).symm.trans hx

/-- The branches keep the component in `B'`. -/
theorem snd_branchMap {d : SimplexCategoryᵒᵖ} (x : (branches q k).obj d) :
    (q.app d ((branchMap H hH).app d x)).2 = (q.app d x.1.1.1).2 := by
  change (q.app d (branchValue H x)).2 = _
  rcases hx : Star.vertexAt x.1.2 (Fin.last _) with _ | ⟨⟨b⟩⟩
  · rw [branchValue_of_none H x hx]
  · rw [branchValue_eq H hH x (mem_pointsOverParts_of_last x hx) (Or.inr hx)]
    exact (hH b).snd_app (⟨x.1.1.1, _⟩, (Star.level _).app d x.1.2)

/-- The part at a vertex of a branch at `b`. -/
theorem obj_branchMap {d : SimplexCategoryᵒᵖ} (x : (branches q k).obj d)
    {b : Fin (π.obj (σ.obj k)).card} (hz : x.1.1.1 ∈ (pointsOverParts q (throughPosition b)).obj d)
    (hx : Star.vertexAt x.1.2 (Fin.last _) = none ∨
      Star.vertexAt x.1.2 (Fin.last _) = some ⟨b⟩) (i : Fin (d.unop.len + 1)) :
    (q.app d ((branchMap H hH).app d x)).1.obj i =
      moveObj throughMap ⟨(q.app d x.1.1.1).1.obj i, hz i⟩
        (Option.elim (Star.vertexAt x.1.2 i) 0 fun _ => 1) := by
  change (q.app d (branchValue H x)).1.obj i = _
  rw [branchValue_eq H hH x hz hx]
  exact (hH b).obj_app (⟨x.1.1.1, hz⟩, (Star.level _).app d x.1.2) i

/-- The branches of a point in a split region stay in it, and their ends always lie in it. -/
theorem branchMap_mem_splitRegion {𝒮 : LowerSet (Finset (Fin (n + 1)))} (h𝒮 : IsSplitBelow k 𝒮)
    {L : Set (SubOperation π σ)} (hL : ∀ y z : SubOperation π σ, (y ⟶ z) → y ∈ L → z ∈ L)
    {B₀ : B'.Subcomplex} {d : SimplexCategoryᵒᵖ} (x : (branches q k).obj d)
    (hx : x.1.1.1 ∈ (splitRegion q 𝒮 L B₀).obj d ∨ x.1.2 ∈ (Star.points Star.leaf).obj d) :
    (branchMap H hH).app d x ∈ (splitRegion q 𝒮 L B₀).obj d := by
  change branchValue H x ∈ _
  rcases hlast : Star.vertexAt x.1.2 (Fin.last _) with _ | ⟨⟨b⟩⟩
  · rw [branchValue_of_none H x hlast]
    refine hx.resolve_right fun h => ?_
    simp only [Star.points, Subfunctor.iSup_obj, Set.mem_iUnion] at h
    obtain ⟨i, hi⟩ := h
    obtain ⟨θ, hθ⟩ := (Subcomplex.mem_ofSimplex_obj_iff _ _).1 hi
    rw [← hθ] at hlast
    exact absurd hlast nofun
  have hz := mem_pointsOverParts_of_last x hlast
  rw [branchValue_eq H hH x hz (Or.inr hlast)]
  rcases hx with hx | hx
  · exact (hH b).mem_splitRegion _ h𝒮.insert_mem throughMap_levels hL hx
  · refine Or.inl (Or.inl (𝒮.lower (fun l hl => ?_) h𝒮.iic))
    obtain ⟨i, hi⟩ := mem_levels.1 hl
    have hi₁ : Option.elim (Star.vertexAt x.1.2 i) (0 : Fin 2) (fun _ => 1) = 1 := by
      simp only [Star.points, Subfunctor.iSup_obj, Set.mem_iUnion] at hx
      obtain ⟨a, ha⟩ := hx
      obtain ⟨θ, hθ⟩ := (Subcomplex.mem_ofSimplex_obj_iff _ _).1 ha
      rw [← hθ]
      rfl
    have ho := (hH b).obj_app (⟨x.1.1.1, hz⟩, (Star.level _).app d x.1.2) i
    change (q.app d _).1.obj i = moveObj throughMap _
      (Option.elim (Star.vertexAt x.1.2 i) 0 fun _ => 1) at ho
    rw [hi₁, moveObj_one] at ho
    let y : throughPosition b := ⟨(q.app d x.1.1.1).1.obj i, hz i⟩
    have hlev : (throughMap y).first ≤ k ∧ (throughMap y).level ≤ k ∧ (throughMap y).last ≤ k :=
      ⟨((throughMap y).first_le.trans (throughMap y).le_last).trans (throughMap_last_le y),
        (throughMap y).le_last.trans (throughMap_last_le y), throughMap_last_le y⟩
    refine Finset.mem_Iic.2 ?_
    change l = ((q.app d _).1.obj i).first ∨ l = ((q.app d _).1.obj i).level ∨
      l = ((q.app d _).1.obj i).last at hi
    rw [ho] at hi
    rcases hi with rfl | rfl | rfl
    exacts [hlev.1, hlev.2.1, hlev.2.2]

end Map

end LanglandsSpectral
