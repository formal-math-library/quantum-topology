import Canon.Lemmas.InfinityCat.KanExtension.InitialSectionOver
import Canon.Lemmas.InfinityCat.KanExtension.Transitivity

/-!
# Fillers of rims are initial over the rim

Let `q : X ⟶ S` be an inner fibration.  A map on the nerve of `K ⋆ [r + 1]` whose cone at the vertex
`0` is a colimit cone over `q` is initial over its restriction to the rim.  So families of maps on
the rim extend when the cones at the vertex `0` are colimit cones over `q`.

## Main results

* `InfinityCat.NerveCone.isInitialOver_restrictOver_rim`
-/

universe u

open CategoryTheory Simplicial SSet Opposite MonoidalCategory CartesianMonoidalCategory
open InfinityCat.Stair InfinityCat.KanExtension

noncomputable section

namespace InfinityCat.NerveCone

variable {K : Type u} [Category.{0} K] {X S : SSet.{u}} {q : X ⟶ S} {r k : ℕ}

/-- The objects of `K ⋆ [r + 1]` besides the vertex `0`. -/
abbrev isAway (z : Join K (Fin (r + 2))) : Prop :=
  z ≠ Join.right 0

variable (K r) in
/-- The objects over the vertex `0` are those of `K`. -/
def belowZero : K ⥤ Below (isAway (K := K) (r := r)) (Join.right 0) where
  obj a := CostructuredArrow.mk (S := ObjectProperty.ι (isAway (K := K) (r := r)))
    (Y := (⟨Join.left a, nofun⟩ : ObjectProperty.FullSubcategory _)) (Join.edge a 0)
  map f := CostructuredArrow.homMk (ObjectProperty.homMk ((Join.inclLeft K _).map f))
    (Subsingleton.elim (α := PUnit) _ _)
  map_id _ := rfl
  map_comp _ _ := rfl

instance : (belowZero K r).Faithful where
  map_injective h := congrArg (fun φ => φ.left.hom.down) h

instance : (belowZero K r).Full where
  map_surjective ψ := ⟨ψ.left.hom.down, rfl⟩

theorem belowZero_bijective : Function.Bijective (belowZero K r).obj := by
  refine ⟨fun a b h => Join.left.inj (congrArg (fun z => z.left.obj) h), fun a => ?_⟩
  obtain ⟨⟨z, hz⟩, f, rfl⟩ := a.mk_surjective
  rcases z with a | l
  · exact ⟨a, rfl⟩
  · exact absurd (congrArg Join.right (le_antisymm (leOfHom f.down) (Fin.zero_le l))) hz

theorem mapPair_belowZero_comp_cone :
    Join.mapPair (belowZero K r) (𝟭 (Fin 1)) ⋙
        cone (isAway (K := K) (r := r)) (ComposableArrows.mk₀ (Join.right 0)) =
      inclZero K (r + 1) := by
  refine CategoryTheory.Functor.hext (fun z => ?_) fun z z' f => ?_
  · rcases z with a | l
    · rfl
    · rfl
  · cases f with
    | left a b g => rfl
    | right a b g =>
      obtain rfl : a = 0 := Subsingleton.elim (α := Fin 1) _ _
      obtain rfl : b = 0 := Subsingleton.elim (α := Fin 1) _ _
      obtain rfl : g = 𝟙 _ := Subsingleton.elim _ _
      exact heq_of_eq ((CategoryTheory.Functor.map_id _ _).trans
        (CategoryTheory.Functor.map_id _ _).symm)
    | edge a b => rfl

/-- The chains whose first component misses a vertex of the rim. -/
def rimPart (K : Type u) [Category.{0} K] (r k : ℕ) :
    (nerve (Join K (Fin (r + 2)) × Fin (k + 1))).Subcomplex :=
  (rim K (r + 1)).preimage (nerveMap (CategoryTheory.Prod.fst _ _))

/-- The chains missing a time and those over the rim are closed under stairs. -/
theorem isStairClosed_rimPart :
    IsStairClosed (isAway (K := K) (r := r)) (missing _ k ⊔ rimPart K r k) where
  mem_of_forall x hx := Or.inr ⟨0, hx⟩
  mem_of_missing x l hl := Or.inl ⟨l, hl⟩
  mem_of_face y a b h hf hy := by
    rcases hy with ⟨l, hl⟩ | ⟨l, hl⟩
    · refine Or.inl ⟨l, fun i e => ?_⟩
      by_cases hi : i = a.succ.castSucc
      · obtain ⟨j, hj⟩ := Fin.exists_succAbove_eq (x := b) (y := a.succ.castSucc)
          (h.succ_lt hf).ne'
        refine hl j ?_
        change (y.obj (a.succ.castSucc.succAbove j)).2 = l
        rw [hj, ← e, hi, ← h.2.2]
        rfl
      · obtain ⟨j, hj⟩ := Fin.exists_succAbove_eq hi
        refine hl j ?_
        change (y.obj (a.succ.castSucc.succAbove j)).2 = l
        rw [hj, e]
    · have key (i : Fin _) (hi : i ≠ a.succ.castSucc) : (y.obj i).1 ≠ .right l := by
        obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hi
        exact hl j
      refine Or.inr ⟨l, fun i => ?_⟩
      change (y.obj i).1 ≠ _
      by_cases hi : i = a.succ.castSucc
      · have h₁ : (y.obj a.castSucc.succ).1 = (y.obj a.castSucc.castSucc).1 :=
          congrArg Comma.right hf
        rw [hi, ← Fin.succ_castSucc, h₁]
        exact key _ (Fin.castSucc_lt_castSucc_iff.2 Fin.castSucc_lt_succ).ne
      · exact key i hi

/-- They are closed under cones. -/
theorem isConeClosed_rimPart :
    IsConeClosed (isAway (K := K) (r := r)) (missing _ k ⊔ rimPart K r k) := by
  rintro n π hπ (⟨l, hl⟩ | ⟨l, hl⟩) d _ ⟨x, rfl⟩
  · refine Or.inl ⟨l, fun i => ?_⟩
    change ((coneFunctor _ π).obj ((x : ComposableArrows _ _).obj i)).2 ≠ l
    rcases (x : ComposableArrows _ _).obj i with a | a
    · exact fun e => hl 0 (hπ.2.trans e)
    · exact hl a
  · refine Or.inr ⟨l, fun i => ?_⟩
    change ((coneFunctor _ π).obj ((x : ComposableArrows _ _).obj i)).1 ≠ .right l
    rcases (x : ComposableArrows _ _).obj i with a | a
    · intro e
      have f : (Join.right l : Join K (Fin (r + 2))) ⟶ .right 0 :=
        eqToHom e.symm ≫ a.hom ≫ eqToHom (not_not.1 hπ.1)
      exact a.left.property (e.trans (congrArg _ (le_antisymm (leOfHom f.down) (Fin.zero_le l))))
    · exact hl a

/-- **Families of maps on rims extend** when the first one has a colimit cone at the vertex `0`. -/
theorem exists_rim_family_extension [InnerFibration q]
    (v : nerve (Join K (Fin (r + 2))) ⊗ Δ[k + 1] ⟶ S)
    (P : nerve (Join K (Fin (r + 2))) ⊗ (∂Δ[k + 1] : SSet.{u}) ⟶ X)
    (B : (rim K (r + 1) : SSet.{u}) ⊗ Δ[k + 1] ⟶ X)
    (hP : P ≫ q = _ ◁ ∂Δ[k + 1].ι ≫ v) (hB : B ≫ q = (rim K (r + 1)).ι ▷ _ ≫ v)
    (hPB : (rim K (r + 1)).ι ▷ _ ≫ P = _ ◁ ∂Δ[k + 1].ι ≫ B)
    (hcolim : IsColimitOver q (nerveMap (inclZero K (r + 1)) ≫
      lift (𝟙 _) (const (boundaryVertex k 0)) ≫ P)) :
    ∃ G : nerve (Join K (Fin (r + 2))) ⊗ Δ[k + 1] ⟶ X, _ ◁ ∂Δ[k + 1].ι ≫ G = P ∧
      (rim K (r + 1)).ι ▷ Δ[k + 1] ≫ G = B ∧ G ≫ q = v := by
  let Q := Join K (Fin (r + 2))
  let M := missing Q (k + 1)
  let R := rimPart K r (k + 1)
  let toP : (M : SSet.{u}) ⟶ nerve Q ⊗ (∂Δ[k + 1] : SSet.{u}) :=
    lift (M.ι ≫ timesSplit Q (k + 1) ≫ fst _ _)
      (Subcomplex.lift (M.ι ≫ timesSplit Q (k + 1) ≫ snd _ _) (by
        rintro d _ ⟨⟨x, l, hl⟩, rfl⟩ hsurj
        obtain ⟨i, hi⟩ := hsurj l
        exact hl i hi))
  let toB : (R : SSet.{u}) ⟶ (rim K (r + 1) : SSet.{u}) ⊗ Δ[k + 1] :=
    lift (Subcomplex.lift (R.ι ≫ timesSplit Q (k + 1) ≫ fst _ _) (by
        rintro d _ ⟨⟨x, hx⟩, rfl⟩
        exact hx)) (R.ι ≫ timesSplit Q (k + 1) ≫ snd _ _)
  obtain ⟨f, hfM, hfR, hfv⟩ := exists_glue_pair M R (toP ≫ P) (toB ≫ B) q (timesSplit Q (k + 1) ≫ v)
    (by rw [Category.assoc, hP]; rfl) (by rw [Category.assoc, hB]; rfl) fun d x hA hB =>
      (congrArg (fun φ => φ.app d (⟨_, hB⟩, (toP.app d ⟨x, hA⟩).2)) hPB).symm
  have hmiss (d) (z : (nerve Q).obj d) : (slice Q (0 : Fin (k + 1 + 1))).app d z ∈ M.obj d :=
    ⟨Fin.last _, fun _ e => Nat.succ_ne_zero k (congrArg Fin.val e).symm⟩
  have hval (d) (z : (nerve Q).obj d) : f.app d ⟨_, Or.inl (hmiss d z)⟩ =
      (lift (𝟙 _) (const (boundaryVertex k 0)) ≫ P).app d z :=
    (congrArg (fun φ => φ.app d ⟨_, hmiss d z⟩) hfM).trans (congrArg (P.app d)
      (Prod.ext rfl (Subtype.ext (stdSimplex.ext _ _ fun _ => rfl))))
  obtain ⟨G, hG, hGv, -⟩ := exists_extension (q := q) isStairClosed_rimPart isConeClosed_rimPart f
    (timesSplit Q (k + 1) ≫ v) hfv fun π hπ => by
      obtain ⟨⟨z, t⟩, rfl⟩ : ∃ a, ComposableArrows.mk₀ a = π := ⟨π.obj 0, ComposableArrows.ext₀ rfl⟩
      obtain rfl : t = 0 := hπ.2
      obtain rfl : z = .right 0 := not_not.1 hπ.1
      have hcF := coneFunctor_zero (Y := isAway (K := K) (r := r)) _ hπ.2
      let c := cone (isAway (K := K) (r := r)) (ComposableArrows.mk₀ (.right 0))
      refine ⟨nerveMap c ≫ lift (𝟙 _) (const (boundaryVertex k 0)) ≫ P, ?_, ?_, fun d x hx => ?_⟩
      · rw [hcF]
        ext d x
        refine (congrArg (fun φ => φ.app d ((nerveMap c).app d x, (const (boundaryVertex k 0) :
          nerve Q ⟶ (∂Δ[k + 1] : SSet.{u})).app d ((nerveMap c).app d x))) hP).trans ?_
        exact congrArg (v.app d) (Prod.ext rfl (stdSimplex.ext _ _ fun _ => rfl))
      · refine (isColimitOver_comp_iff (belowZero K r) belowZero_bijective).1 ?_
        exact (congrArg (fun F => IsColimitOver q (nerveMap F ≫ _)) mapPair_belowZero_comp_cone).mpr
          hcolim
      · refine (hval d ((nerveMap c).app d x)).symm.trans (congrArg (f.app d) (Subtype.ext ?_))
        exact (congrArg (fun F : Join (Below isAway (Join.right 0)) (Fin 1) ⥤ _ =>
          (nerveMap F).app d x) hcF).symm
  refine ⟨timesJoin Q (k + 1) ≫ G, ?_, ?_, ?_⟩
  · ext d ⟨z, s⟩
    have hs : (timesJoin Q (k + 1)).app d (z, s.1) ∈ M.obj d := by
      obtain ⟨l, hl⟩ := not_forall.1 s.2
      exact ⟨l, fun j hj => hl ⟨j, hj⟩⟩
    refine (congrArg (fun φ => φ.app d ⟨_, Or.inl hs⟩) hG).trans ?_
    refine (congrArg (fun φ => φ.app d ⟨_, hs⟩) hfM).trans (congrArg (P.app d) ?_)
    exact Prod.ext rfl (Subtype.ext (stdSimplex.ext _ _ fun _ => rfl))
  · ext d ⟨z, s⟩
    have hz : (timesJoin Q (k + 1)).app d (z.1, s) ∈ R.obj d := z.2
    refine (congrArg (fun φ => φ.app d ⟨_, Or.inr hz⟩) hG).trans ?_
    refine (congrArg (fun φ => φ.app d ⟨_, hz⟩) hfR).trans (congrArg (B.app d) ?_)
    exact Prod.ext rfl (stdSimplex.ext _ _ fun _ => rfl)
  · rw [Category.assoc, hGv, ← Category.assoc, timesJoin_timesSplit, Category.id_comp]

/-- **Fillers of rims are initial over the rim.** -/
theorem isInitialOver_restrictOver_rim [InnerFibration q] {g : nerve (Join K (Fin (r + 2))) ⟶ X}
    (hg : IsColimitOver q (nerveMap (inclZero K (r + 1)) ≫ g)) :
    IsInitialOver (restrictOver (rim K (r + 1)).ι q) (homVertexEquiv _ X g) :=
  isInitialOver_restrictOver fun k v P B hP hB hPB hPa =>
    exists_rim_family_extension v P B hP hB hPB (by rwa [hPa])

end InfinityCat.NerveCone

end
