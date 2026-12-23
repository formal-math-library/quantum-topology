import Canon.Lemmas.InfinityCat.LeftAnodyneHomotopy
import Canon.Lemmas.InfinityCat.TwistedArrow.Copy
import Mathlib.AlgebraicTopology.SimplicialSet.SubcomplexColimits

/-!
# Pairs in the doubled simplex

Let `N` be the poset of pairs `(a, b)` of a vertex `a` of `Δ[n]` and a position `b` of the doubled
simplex that comes after the first copy of `a`, ordered by growing `a` and `b`.  Its nerve is the
simplicial subset `pairs n` of `Δ[n] ⊗ Δ[2n + 1]`.  The pairs whose position is in the first half
are a deformation retract from above, and so the union of these with the pairs supported on any
family of sets of vertices is left anodyne in all pairs.

## Main results

* `SSet.TwistedArrow.chain`: a simplex of pairs as a map of doubled simplices.
* `SSet.TwistedArrow.leftAnodyne_homOfLE_pairs`: the union of the first half and the faces is left
  anodyne in all pairs.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite

namespace SSet.TwistedArrow

open SimplexCategory

/-- The product of a simplex with its double. -/
abbrev PairSpace (n : ℕ) : SSet.{u} := Δ[n] ⊗ Δ[(edgewise.obj ⦋n⦌).len]

variable {n : ℕ}

/-- The pairs of a vertex and a position after its first copy. -/
def pairs (n : ℕ) : (PairSpace.{u} n).Subcomplex where
  obj _ := {z | ∀ i,
    leftCopy (m := ⦋n⦌) (stdSimplex.asOrderHom z.1 i) ≤ stdSimplex.asOrderHom z.2 i}
  map _ _ hz _ := hz _

/-- The positions lie in the first half. -/
def IsLow {d : SimplexCategoryᵒᵖ} (z : (PairSpace.{u} n).obj d) : Prop :=
  ∀ i, stdSimplex.asOrderHom z.2 i ≤ leftCopy (m := ⦋n⦌) 0

/-- Only vertices of `S` and their copies are used. -/
def IsOn (S : Finset (Fin (n + 1))) {d : SimplexCategoryᵒᵖ} (z : (PairSpace.{u} n).obj d) : Prop :=
  ∀ i, stdSimplex.asOrderHom z.1 i ∈ S ∧ ∀ a, (leftCopy (m := ⦋n⦌) a = stdSimplex.asOrderHom z.2 i ∨
    rightCopy (m := ⦋n⦌) a = stdSimplex.asOrderHom z.2 i) → a ∈ S

/-- The first half of the pairs. -/
def lowPairs (n : ℕ) : (PairSpace.{u} n).Subcomplex where
  obj d := {z | z ∈ (pairs n).obj d ∧ IsLow z}
  map f _ hz := ⟨(pairs n).map f hz.1, fun _ => hz.2 _⟩

/-- The pairs on a set of vertices. -/
def pairsOn (S : Finset (Fin (n + 1))) : (PairSpace.{u} n).Subcomplex where
  obj d := {z | z ∈ (pairs n).obj d ∧ IsOn S z}
  map f _ hz := ⟨(pairs n).map f hz.1, fun _ => hz.2 _⟩

/-- The first half on `T` together with the pairs on the sets of a family. -/
def lowOrOn (T : Finset (Fin (n + 1))) {m : ℕ} (S : Fin m → Finset (Fin (n + 1))) :
    (PairSpace.{u} n).Subcomplex where
  obj d := {z | z ∈ (pairs n).obj d ∧ ((IsLow z ∧ IsOn T z) ∨ ∃ k, IsOn (S k) z)}
  map f _ hz := ⟨(pairs n).map f hz.1, hz.2.imp (fun h => ⟨fun _ => h.1 _, fun _ => h.2 _⟩)
    fun ⟨k, hk⟩ => ⟨k, fun _ => hk _⟩⟩

/-- The first half on a set of vertices. -/
def lowPairsOn (T : Finset (Fin (n + 1))) : (PairSpace.{u} n).Subcomplex := lowPairs n ⊓ pairsOn T

lemma mem_lowPairsOn {T : Finset (Fin (n + 1))} {d : SimplexCategoryᵒᵖ}
    {z : (PairSpace.{u} n).obj d} :
    z ∈ (lowPairsOn T).obj d ↔ z ∈ (pairs n).obj d ∧ IsLow z ∧ IsOn T z :=
  ⟨fun h => ⟨h.1.1, h.1.2, h.2.2⟩, fun h => ⟨⟨h.1, h.2.1⟩, h.1, h.2.2⟩⟩

lemma isOn_inter {S T : Finset (Fin (n + 1))} {d : SimplexCategoryᵒᵖ}
    {z : (PairSpace.{u} n).obj d} : IsOn (S ∩ T) z ↔ IsOn S z ∧ IsOn T z := by
  simp only [IsOn, Finset.mem_inter]
  exact ⟨fun h => ⟨fun i => ⟨(h i).1.1, fun a ha => ((h i).2 a ha).1⟩,
    fun i => ⟨(h i).1.2, fun a ha => ((h i).2 a ha).2⟩⟩,
    fun h i => ⟨⟨(h.1 i).1, (h.2 i).1⟩, fun a ha => ⟨(h.1 i).2 a ha, (h.2 i).2 a ha⟩⟩⟩

lemma isOn_mono {S T : Finset (Fin (n + 1))} (hST : S ⊆ T) {d : SimplexCategoryᵒᵖ}
    {z : (PairSpace.{u} n).obj d} (h : IsOn S z) : IsOn T z :=
  fun i => ⟨hST (h i).1, fun a ha => hST ((h i).2 a ha)⟩

/-- A simplex of a standard simplex is given by its vertices. -/
lemma objEquiv_symm_mk_asOrderHom {N : ℕ} {d : SimplexCategoryᵒᵖ}
    (x : (Δ[N] : SSet.{u}).obj d) (g : Fin (d.unop.len + 1) → Fin (N + 1)) (hg : Monotone g)
    (h : ∀ i, g i = stdSimplex.asOrderHom x i) :
    stdSimplex.objEquiv.symm (Hom.mk ⟨g, hg⟩) = x := by
  apply stdSimplex.objEquiv.injective
  rw [Equiv.apply_symm_apply]
  ext i : 3
  exact h i

/-- An inclusion between equal simplicial subsets is left anodyne. -/
lemma leftAnodyne_homOfLE_of_ge {X : SSet.{u}} {A B : X.Subcomplex} (h : A ≤ B) (h' : B ≤ A) :
    leftAnodyne (Subcomplex.homOfLE h) := by
  obtain rfl := le_antisymm h h'
  exact MorphismProperty.id_mem leftAnodyne _

lemma lowPairsOn_le (T : Finset (Fin (n + 1))) : lowPairsOn.{u} T ≤ pairsOn T := inf_le_right

/-- The first half deforms in the pairs on a set of vertices onto it. -/
theorem leftAnodyne_lowPairsOn (T : Finset (Fin (n + 1))) :
    leftAnodyne (Subcomplex.homOfLE (lowPairsOn_le.{u} T)) := by
  rcases T.eq_empty_or_nonempty with rfl | hT
  · exact leftAnodyne_homOfLE_of_ge _ fun d z hz =>
      absurd (hz.2 0).1 (Finset.notMem_empty _)
  let m := T.min' hT
  let c := leftCopy (m := ⦋n⦌) m
  have hc : ∀ {a : Fin (n + 1)}, a ∈ T → leftCopy (m := ⦋n⦌) a ≤ c := fun {a} ha =>
    le_of_not_gt fun h => (leftCopy_lt_leftCopy.1 h).not_ge (T.min'_le a ha)
  have hc₀ : c ≤ leftCopy (m := ⦋n⦌) 0 :=
    le_of_not_gt fun h => (Fin.not_lt_zero _) (leftCopy_lt_leftCopy.1 h)
  -- positions of the first half on `T` are below `c`
  have hlow : ∀ {d : SimplexCategoryᵒᵖ} {z : (PairSpace.{u} n).obj d}, IsLow z → IsOn T z →
      ∀ i, stdSimplex.asOrderHom z.2 i ≤ c := fun {d z} h₁ h₂ i => by
    rcases exists_copy (m := ⦋n⦌) (stdSimplex.asOrderHom z.2 i) with ⟨a, ha⟩ | ⟨a, ha⟩
    · exact ha ▸ hc ((h₂ i).2 a (Or.inl ha))
    · exact absurd (h₁ i) (ha ▸ (leftCopy_lt_rightCopy 0 a).not_ge)
  have hmin : ∀ {d : SimplexCategoryᵒᵖ} {z : (PairSpace.{u} n).obj d}, z ∈ (pairsOn T).obj d →
      ∀ i, leftCopy (m := ⦋n⦌) (stdSimplex.asOrderHom z.1 i) ≤
          min (stdSimplex.asOrderHom z.2 i) c ∧
        ∀ a, (leftCopy (m := ⦋n⦌) a = min (stdSimplex.asOrderHom z.2 i) c ∨
          rightCopy (m := ⦋n⦌) a = min (stdSimplex.asOrderHom z.2 i) c) → a ∈ T :=
    fun {d z} hz i => by
      refine ⟨le_min (hz.1 i) (hc (hz.2 i).1), fun a ha => ?_⟩
      rcases min_choice (stdSimplex.asOrderHom z.2 i) c with h | h <;> rw [h] at ha
      · exact (hz.2 i).2 a ha
      · rcases ha with ha | ha
        · exact leftCopy_injective ha ▸ T.min'_mem hT
        · exact absurd ha (leftCopy_lt_rightCopy m a).ne'
  let r : (pairsOn.{u} T : SSet.{u}) ⟶ lowPairsOn T :=
    { app := fun d => ↾fun z => ⟨(z.1.1, stdSimplex.objEquiv.symm (Hom.mk
          ⟨fun i => min (stdSimplex.asOrderHom z.1.2 i) c,
            fun i k h => min_le_min_right c ((stdSimplex.asOrderHom z.1.2).monotone h)⟩)),
        mem_lowPairsOn.2 ⟨fun i => (hmin z.2 i).1,
          fun i => (min_le_right _ _).trans hc₀,
          fun i => ⟨(z.2.2 i).1, (hmin z.2 i).2⟩⟩⟩
      naturality := fun _ _ _ => rfl }
  let f : ∀ {d : SimplexCategoryᵒᵖ}, (PairSpace.{u} n).obj d → (Δ[1] : SSet.{u}).obj d →
      Fin (d.unop.len + 1) → Fin ((edgewise.obj ⦋n⦌).len + 1) := fun {d} z t i =>
    if stdSimplex.asOrderHom t i = 0 then min (stdSimplex.asOrderHom z.2 i) c
      else stdSimplex.asOrderHom z.2 i
  have hf : ∀ {d : SimplexCategoryᵒᵖ} (z : (PairSpace.{u} n).obj d) (t : (Δ[1] : SSet.{u}).obj d),
      Monotone (f z t) := fun z t i k h => by
    simp only [f]
    split_ifs with hi hk hk
    · exact min_le_min_right c ((stdSimplex.asOrderHom z.2).monotone h)
    · exact (min_le_left _ _).trans ((stdSimplex.asOrderHom z.2).monotone h)
    · exact absurd (le_antisymm (((stdSimplex.asOrderHom t).monotone h).trans hk.le)
        (Fin.zero_le _)) hi
    · exact (stdSimplex.asOrderHom z.2).monotone h
  let H : (pairsOn.{u} T : SSet.{u}) ⊗ Δ[1] ⟶ pairsOn T :=
    { app := fun d => ↾fun w => ⟨(w.1.1.1, stdSimplex.objEquiv.symm
          (Hom.mk ⟨f w.1.1 w.2, hf w.1.1 w.2⟩)), by
        have key : ∀ i, leftCopy (m := ⦋n⦌) (stdSimplex.asOrderHom w.1.1.1 i) ≤ f w.1.1 w.2 i ∧
            ∀ a, (leftCopy (m := ⦋n⦌) a = f w.1.1 w.2 i ∨
              rightCopy (m := ⦋n⦌) a = f w.1.1 w.2 i) → a ∈ T := fun i => by
          simp only [f]
          split_ifs
          · exact hmin w.1.2 i
          · exact ⟨w.1.2.1 i, (w.1.2.2 i).2⟩
        exact ⟨fun i => (key i).1, fun i => ⟨(w.1.2.2 i).1, (key i).2⟩⟩⟩
      naturality := fun _ _ _ => rfl }
  refine leftAnodyne_of_deformation _ r H (fst _ _) ?_ ?_ ?_
  · ext d z
    refine Subtype.ext (Prod.ext rfl ?_)
    refine objEquiv_symm_mk_asOrderHom _ _ _ fun i => ?_
    exact if_pos rfl
  · ext d z
    refine Subtype.ext (Prod.ext rfl ?_)
    refine objEquiv_symm_mk_asOrderHom _ _ _ fun i => ?_
    change (if (1 : Fin 2) = 0 then _ else _) = _
    exact if_neg (by decide)
  · ext d ⟨z, t⟩
    refine Subtype.ext (Prod.ext rfl (Eq.symm ?_))
    refine objEquiv_symm_mk_asOrderHom _ _ _ fun i => ?_
    change (if stdSimplex.asOrderHom t i = 0 then _ else _) = _
    split_ifs
    · exact min_eq_left (hlow (mem_lowPairsOn.1 z.2).2.1 (mem_lowPairsOn.1 z.2).2.2 i)
    · rfl

lemma lowPairsOn_le_lowOrOn (T : Finset (Fin (n + 1))) {m : ℕ} (S : Fin m → Finset (Fin (n + 1))) :
    lowPairsOn.{u} T ≤ lowOrOn T S :=
  fun _ _ hz => ⟨(mem_lowPairsOn.1 hz).1, Or.inl (mem_lowPairsOn.1 hz).2⟩

/-- The first half is left anodyne in its union with pairs on subsets. -/
theorem leftAnodyne_lowPairsOn_lowOrOn : ∀ (m : ℕ) (T : Finset (Fin (n + 1)))
    (S : Fin m → Finset (Fin (n + 1))), (∀ k, S k ⊆ T) →
    leftAnodyne (Subcomplex.homOfLE (lowPairsOn_le_lowOrOn.{u} T S))
  | 0, T, S, _ => leftAnodyne_homOfLE_of_ge _ fun d z hz =>
      mem_lowPairsOn.2 ⟨hz.1, hz.2.resolve_right fun ⟨k, _⟩ => k.elim0⟩
  | m + 1, T, S, hS => by
    let L := S (Fin.last m)
    let old : (PairSpace.{u} n).Subcomplex := lowOrOn T (S ∘ Fin.castSucc)
    let inter : (PairSpace.{u} n).Subcomplex := lowOrOn L fun k : Fin m => S k.castSucc ∩ L
    have hinter : inter ≤ pairsOn L := fun d z hz => ⟨hz.1, hz.2.elim (·.2) fun ⟨k, hk⟩ =>
      (isOn_inter.1 hk).2⟩
    have h₁ : old ⊓ pairsOn L = inter := by
      refine le_antisymm ?_ ?_
      · intro d z hz
        exact ⟨hz.1.1, hz.1.2.imp (fun h => ⟨h.1, hz.2.2⟩) fun ⟨k, hk⟩ =>
          ⟨k, isOn_inter.2 ⟨hk, hz.2.2⟩⟩⟩
      · intro d z hz
        exact ⟨⟨hz.1, hz.2.imp (fun h => ⟨h.1, isOn_mono (hS _) h.2⟩) fun ⟨k, hk⟩ =>
          ⟨k, (isOn_inter.1 hk).1⟩⟩, hinter d hz⟩
    have h₂ : old ⊔ pairsOn L = lowOrOn T S := by
      refine le_antisymm (sup_le (fun d z hz => ⟨hz.1, hz.2.imp id fun ⟨k, hk⟩ =>
        ⟨k.castSucc, hk⟩⟩) fun d z hz => ⟨hz.1, Or.inr ⟨Fin.last m, hz.2⟩⟩) fun d z hz => ?_
      rcases hz.2 with h | ⟨k, hk⟩
      · exact Or.inl ⟨hz.1, Or.inl h⟩
      · induction k using Fin.lastCases with
        | last => exact Or.inr ⟨hz.1, hk⟩
        | cast k => exact Or.inl ⟨hz.1, Or.inr ⟨k, hk⟩⟩
    have sq : Subcomplex.BicartSq inter old (pairsOn L) (lowOrOn T S) := ⟨h₂, h₁⟩
    have hattach : leftAnodyne (Subcomplex.homOfLE hinter) := by
      refine leftAnodyne_of_comp_left (Subcomplex.homOfLE (lowPairsOn_le_lowOrOn L _)) _
        (leftAnodyne_lowPairsOn_lowOrOn m L _ fun k => Finset.inter_subset_right) ?_
      exact leftAnodyne_lowPairsOn L
    exact leftAnodyne.comp_mem _ _ (leftAnodyne_lowPairsOn_lowOrOn m T _ fun k => hS _)
      (MorphismProperty.of_isPushout sq.isPushout hattach)

/-- The first half and all faces. -/
abbrev boundaryPairs (n : ℕ) : (PairSpace.{u} n).Subcomplex :=
  lowOrOn Finset.univ fun k : Fin (n + 1) => Finset.univ.erase k

lemma boundaryPairs_le : boundaryPairs.{u} n ≤ pairs n := fun _ _ hz => hz.1

/-- The first half and the faces are left anodyne in all pairs. -/
theorem leftAnodyne_homOfLE_pairs (n : ℕ) :
    leftAnodyne (Subcomplex.homOfLE (boundaryPairs_le.{u} (n := n))) := by
  have h : ∀ (Q : (PairSpace.{u} n).Subcomplex), pairsOn Finset.univ = Q →
      ∀ hQ : boundaryPairs n ≤ Q, leftAnodyne (Subcomplex.homOfLE hQ) := by
    rintro _ rfl hQ
    exact leftAnodyne_of_comp_left (Subcomplex.homOfLE (lowPairsOn_le_lowOrOn Finset.univ _)) _
      (leftAnodyne_lowPairsOn_lowOrOn _ _ _ fun _ => Finset.subset_univ _)
      (leftAnodyne_lowPairsOn Finset.univ)
  exact h _ (le_antisymm (fun _ _ hz => hz.1)
    fun _ _ hz => ⟨hz, fun _ => ⟨Finset.mem_univ _, fun _ _ => Finset.mem_univ _⟩⟩) _


/-- The first half lies in the pairs. -/
lemma lowPairs_le : lowPairs.{u} n ≤ pairs n := fun _ _ hz => hz.1

/-- The map of pairs of a map of simplices. -/
def pairsMap {m k : ℕ} (θ : ⦋m⦌ ⟶ ⦋k⦌) : (pairs.{u} m : SSet.{u}) ⟶ pairs k where
  app d := ↾fun z => ⟨(stdSimplex.objEquiv.symm (stdSimplex.objEquiv z.1.1 ≫ θ),
      stdSimplex.objEquiv.symm (show d.unop ⟶ ⦋(edgewise.obj ⦋k⦌).len⦌ from
        stdSimplex.objEquiv z.1.2 ≫ edgewise.map θ)), fun i => by
    have h := (edgewise.map θ).toOrderHom.monotone (z.2 i)
    rw [edgewise_map_leftCopy] at h
    exact h⟩
  naturality _ _ _ := rfl

/-- Pairs are mapped functorially. -/
lemma pairsMap_id (k : ℕ) : pairsMap.{u} (𝟙 ⦋k⦌) = 𝟙 _ := by
  ext d z
  refine Subtype.ext (Prod.ext ?_ ?_) <;> apply stdSimplex.objEquiv.injective
  · ext i : 3
    rfl
  · ext i : 3
    change (edgewise.map (𝟙 ⦋k⦌)).toOrderHom (stdSimplex.asOrderHom z.1.2 i) = _
    rw [edgewise.map_id]
    rfl

/-- Pairs are mapped functorially. -/
lemma pairsMap_comp {l m k : ℕ} (θ : ⦋l⦌ ⟶ ⦋m⦌) (θ' : ⦋m⦌ ⟶ ⦋k⦌) :
    pairsMap.{u} (θ ≫ θ') = pairsMap θ ≫ pairsMap θ' := by
  ext d z
  refine Subtype.ext (Prod.ext rfl ?_)
  apply stdSimplex.objEquiv.injective
  change stdSimplex.objEquiv z.1.2 ≫ edgewise.map (θ ≫ θ') = _
  rw [edgewise.map_comp]
  rfl

/-- A monomorphism of simplices gives one of pairs. -/
lemma pairsMap_injective {m k : ℕ} {θ : ⦋m⦌ ⟶ ⦋k⦌} (hθ : StrictMono θ.toOrderHom)
    {d : SimplexCategoryᵒᵖ} {a b : (pairs.{u} m : SSet.{u}).obj d}
    (h : (pairsMap θ).app d a = (pairsMap θ).app d b) : a = b :=
  Subtype.ext (Prod.ext
    (stdSimplex.objEquiv.injective (comp_injective θ hθ
      (congrArg (fun z => stdSimplex.objEquiv z.1.1) h)))
    (stdSimplex.objEquiv.injective (comp_injective (edgewise.map θ)
      (strictMono_edgewise_map θ hθ) (congrArg (fun z => stdSimplex.objEquiv z.1.2) h))))

/-- The pairs supported on the image of a monomorphism come from it. -/
lemma exists_pairsMap_eq {m k : ℕ} (θ : ⦋m⦌ ⟶ ⦋k⦌) (hθ : StrictMono θ.toOrderHom)
    {d : SimplexCategoryᵒᵖ} (z : (pairs.{u} k : SSet.{u}).obj d) {S : Finset (Fin (k + 1))}
    (hz : IsOn S z.1) (hS : ∀ a ∈ S, ∃ c, θ.toOrderHom c = a) :
    ∃ a, (pairsMap θ).app d a = z := by
  obtain ⟨f, hf⟩ := exists_comp_eq_of_forall_mem_range θ hθ (stdSimplex.objEquiv z.1.1)
    fun i => hS _ (hz i).1
  obtain ⟨g, hg⟩ := exists_comp_edgewise_map_eq θ hθ
    (show d.unop ⟶ edgewise.obj ⦋k⦌ from stdSimplex.objEquiv z.1.2)
    fun i a ha => hS _ ((hz i).2 a ha)
  refine ⟨⟨(stdSimplex.objEquiv.symm f,
    stdSimplex.objEquiv.symm (show d.unop ⟶ ⦋(edgewise.obj ⦋m⦌).len⦌ from g)), fun i => ?_⟩,
    Subtype.ext (Prod.ext ?_ ?_)⟩
  · refine (strictMono_edgewise_map θ hθ).le_iff_le.1 ?_
    rw [edgewise_map_leftCopy]
    change leftCopy (m := ⦋k⦌) ((f ≫ θ).toOrderHom i) ≤ (g ≫ edgewise.map θ).toOrderHom i
    rw [hf, hg]
    exact z.2 i
  · apply stdSimplex.objEquiv.injective
    exact hf
  · apply stdSimplex.objEquiv.injective
    exact hg

/-- The image of a map of simplices supports the pairs coming from it. -/
lemma isOn_pairsMap {m k : ℕ} (θ : ⦋m⦌ ⟶ ⦋k⦌) {d : SimplexCategoryᵒᵖ}
    (a : (pairs.{u} m : SSet.{u}).obj d) {S : Finset (Fin (k + 1))}
    (hS : ∀ c, θ.toOrderHom c ∈ S) : IsOn S ((pairsMap θ).app d a).1 := fun i =>
  ⟨hS _, fun b hb => by
    obtain ⟨c, rfl⟩ := exists_of_comp_edgewise_map θ
      (show d.unop ⟶ edgewise.obj ⦋m⦌ from stdSimplex.objEquiv a.1.2) i hb
    exact hS c⟩

/-- Maps out of a doubled simplex are determined on the two copies. -/
lemma hom_ext_copy {l : SimplexCategory} {k : SimplexCategory} {φ ψ : edgewise.obj l ⟶ k}
    (h₁ : ∀ a, φ.toOrderHom (leftCopy a) = ψ.toOrderHom (leftCopy a))
    (h₂ : ∀ a, φ.toOrderHom (rightCopy a) = ψ.toOrderHom (rightCopy a)) : φ = ψ := by
  ext p : 3
  rcases exists_copy p with ⟨a, rfl⟩ | ⟨a, rfl⟩
  exacts [h₁ a, h₂ a]

variable {d : SimplexCategoryᵒᵖ}

/-- A simplex of pairs as a map of doubled simplices: the first copies go to first copies of the
vertices and the second copies to the positions. -/
lemma existsUnique_chain (z : (pairs.{u} n : SSet.{u}).obj d) :
    ∃! φ : edgewise.obj d.unop ⟶ edgewise.obj ⦋n⦌,
      (∀ a, φ.toOrderHom (leftCopy a) = leftCopy (m := ⦋n⦌) (stdSimplex.asOrderHom z.1.1 a)) ∧
      ∀ a, φ.toOrderHom (rightCopy a) = stdSimplex.asOrderHom z.1.2 a := by
  let v : Fin ((edgewise.obj d.unop).len + 1) → Fin ((edgewise.obj ⦋n⦌).len + 1) := fun p =>
    if h : (p : ℕ) ≤ d.unop.len then
      leftCopy (m := ⦋n⦌) (stdSimplex.asOrderHom z.1.1 ⟨d.unop.len - p, by omega⟩)
    else stdSimplex.asOrderHom z.1.2 ⟨p - (d.unop.len + 1), by
      have : (p : ℕ) < d.unop.len + d.unop.len + 1 + 1 := p.isLt
      omega⟩
  have hl : ∀ a, v (leftCopy a) = leftCopy (m := ⦋n⦌) (stdSimplex.asOrderHom z.1.1 a) := fun a => by
    have ha : (leftCopy a : ℕ) = d.unop.len - a := leftCopy_val a
    have := a.isLt
    simp only [v]
    rw [dif_pos (by omega)]
    exact congrArg (fun b => leftCopy (m := ⦋n⦌) (stdSimplex.asOrderHom z.1.1 b))
      (Fin.ext (by dsimp only; omega))
  have hr : ∀ a, v (rightCopy a) = stdSimplex.asOrderHom z.1.2 a := fun a => by
    have ha : (rightCopy a : ℕ) = d.unop.len + 1 + a := rightCopy_val a
    simp only [v]
    rw [dif_neg (by omega)]
    exact congrArg (stdSimplex.asOrderHom z.1.2) (Fin.ext (by dsimp only; omega))
  have hv : Monotone v := fun p p' hp => by
    rcases exists_copy p with ⟨a, rfl⟩ | ⟨a, rfl⟩ <;>
      rcases exists_copy p' with ⟨b, rfl⟩ | ⟨b, rfl⟩ <;> simp only [hl, hr]
    · refine le_of_not_gt fun h => ?_
      exact hp.not_gt (leftCopy_lt_leftCopy.2 (lt_of_not_ge fun hle =>
        (leftCopy_lt_leftCopy.1 h).not_ge ((stdSimplex.asOrderHom z.1.1).monotone hle)))
    · refine le_trans ?_ ((z.2 0).trans
        ((stdSimplex.asOrderHom z.1.2).monotone (Fin.zero_le b)))
      exact le_of_not_gt fun h => (leftCopy_lt_leftCopy.1 h).not_ge
        ((stdSimplex.asOrderHom z.1.1).monotone (Fin.zero_le a))
    · exact absurd hp (leftCopy_lt_rightCopy b a).not_ge
    · exact (stdSimplex.asOrderHom z.1.2).monotone
        (le_of_not_gt fun h => hp.not_gt (rightCopy_lt_rightCopy.2 h))
  exact ⟨Hom.mk ⟨v, hv⟩, ⟨hl, hr⟩, fun φ hφ => hom_ext_copy
    (fun a => (hφ.1 a).trans (hl a).symm) (fun a => (hφ.2 a).trans (hr a).symm)⟩

/-- The map of doubled simplices of a simplex of pairs. -/
noncomputable def chain (z : (pairs.{u} n : SSet.{u}).obj d) :
    edgewise.obj d.unop ⟶ edgewise.obj ⦋n⦌ :=
  (existsUnique_chain z).choose

lemma chain_leftCopy (z : (pairs.{u} n : SSet.{u}).obj d) (a : Fin (d.unop.len + 1)) :
    (chain z).toOrderHom (leftCopy a) =
      leftCopy (m := ⦋n⦌) (stdSimplex.asOrderHom z.1.1 a) :=
  (existsUnique_chain z).choose_spec.1.1 a

lemma chain_rightCopy (z : (pairs.{u} n : SSet.{u}).obj d) (a : Fin (d.unop.len + 1)) :
    (chain z).toOrderHom (rightCopy a) = stdSimplex.asOrderHom z.1.2 a :=
  (existsUnique_chain z).choose_spec.1.2 a

lemma eq_chain (z : (pairs.{u} n : SSet.{u}).obj d) {φ : edgewise.obj d.unop ⟶ edgewise.obj ⦋n⦌}
    (h₁ : ∀ a, φ.toOrderHom (leftCopy a) = leftCopy (m := ⦋n⦌) (stdSimplex.asOrderHom z.1.1 a))
    (h₂ : ∀ a, φ.toOrderHom (rightCopy a) = stdSimplex.asOrderHom z.1.2 a) : φ = chain z :=
  (existsUnique_chain z).choose_spec.2 φ ⟨h₁, h₂⟩

/-- The chain of a face of a simplex of pairs. -/
lemma chain_map {d' : SimplexCategoryᵒᵖ} (ψ : d ⟶ d') (z : (pairs.{u} n : SSet.{u}).obj d) :
    chain ((pairs n : SSet.{u}).map ψ z) = edgewise.map ψ.unop ≫ chain z := by
  refine (eq_chain _ (fun a => ?_) fun a => ?_).symm
  · change (chain z).toOrderHom ((edgewise.map ψ.unop).toOrderHom (leftCopy a)) = _
    rw [edgewise_map_leftCopy, chain_leftCopy]
    rfl
  · change (chain z).toOrderHom ((edgewise.map ψ.unop).toOrderHom (rightCopy a)) = _
    rw [edgewise_map_rightCopy, chain_rightCopy]
    rfl

/-- The chain of the image of a simplex of pairs. -/
lemma chain_pairsMap {m k : ℕ} (θ : ⦋m⦌ ⟶ ⦋k⦌) (z : (pairs.{u} m : SSet.{u}).obj d) :
    chain ((pairsMap θ).app d z) = chain z ≫ edgewise.map θ := by
  refine (eq_chain _ (fun a => ?_) fun a => ?_).symm
  · change (edgewise.map θ).toOrderHom ((chain z).toOrderHom (leftCopy a)) = _
    rw [chain_leftCopy, edgewise_map_leftCopy]
    rfl
  · change (edgewise.map θ).toOrderHom ((chain z).toOrderHom (rightCopy a)) = _
    rw [chain_rightCopy]
    rfl

/-- The chain on the first half. -/
lemma inl'_comp_chain (z : (pairs.{u} n : SSet.{u}).obj d) :
    AugmentedSimplexCategory.inl' (rev.obj d.unop) d.unop ≫ chain z =
      rev.map (stdSimplex.objEquiv z.1.1) ≫
        AugmentedSimplexCategory.inl' (rev.obj ⦋n⦌) ⦋n⦌ := by
  ext a : 3
  change (chain z).toOrderHom ((AugmentedSimplexCategory.inl' _ _).toOrderHom a) =
    (AugmentedSimplexCategory.inl' _ _).toOrderHom
      ((stdSimplex.asOrderHom z.1.1 a.rev).rev)
  refine Eq.trans ?_ (chain_leftCopy z a.rev)
  exact congrArg (fun b => (chain z).toOrderHom ((AugmentedSimplexCategory.inl' _ _).toOrderHom b))
    (Fin.rev_rev a).symm

/-- The chain on the second half. -/
lemma inr'_comp_chain (z : (pairs.{u} n : SSet.{u}).obj d) :
    AugmentedSimplexCategory.inr' d.unop d.unop ≫ chain z =
      (show d.unop ⟶ edgewise.obj ⦋n⦌ from stdSimplex.objEquiv z.1.2) := by
  ext a : 3
  exact chain_rightCopy z a

/-- In the first half the chain comes from that half. -/
lemma existsUnique_lowChain (z : (lowPairs.{u} n : SSet.{u}).obj d) :
    ∃! φ : edgewise.obj d.unop ⟶ rev.obj ⦋n⦌,
      φ ≫ AugmentedSimplexCategory.inl' (rev.obj ⦋n⦌) ⦋n⦌ = chain ⟨z.1, z.2.1⟩ := by
  obtain ⟨φ, hφ⟩ := exists_comp_eq_of_forall_mem_range
    (AugmentedSimplexCategory.inl' (rev.obj ⦋n⦌) ⦋n⦌) strictMono_inl' (chain ⟨z.1, z.2.1⟩)
    fun p => by
      rcases exists_copy (m := ⦋n⦌) ((chain ⟨z.1, z.2.1⟩).toOrderHom p) with ⟨b, hb⟩ | ⟨b, hb⟩
      · exact ⟨b.rev, hb⟩
      · rcases exists_copy p with ⟨a, rfl⟩ | ⟨a, rfl⟩
        · exact absurd (hb.trans (chain_leftCopy _ a)) (leftCopy_lt_rightCopy _ _).ne'
        · refine absurd (z.2.2 a) (not_le.2 ?_)
          exact (leftCopy_lt_rightCopy 0 b).trans_eq (hb.trans (chain_rightCopy _ a))
  exact ⟨φ, hφ, fun ψ hψ => comp_injective _ strictMono_inl' (hψ.trans hφ.symm)⟩

/-- The chain of a simplex of pairs in the first half. -/
noncomputable def lowChain (z : (lowPairs.{u} n : SSet.{u}).obj d) :
    edgewise.obj d.unop ⟶ rev.obj ⦋n⦌ :=
  (existsUnique_lowChain z).choose

lemma lowChain_comp (z : (lowPairs.{u} n : SSet.{u}).obj d) :
    lowChain z ≫ AugmentedSimplexCategory.inl' (rev.obj ⦋n⦌) ⦋n⦌ = chain ⟨z.1, z.2.1⟩ :=
  (existsUnique_lowChain z).choose_spec.1

lemma eq_lowChain (z : (lowPairs.{u} n : SSet.{u}).obj d) {φ : edgewise.obj d.unop ⟶ rev.obj ⦋n⦌}
    (h : φ ≫ AugmentedSimplexCategory.inl' (rev.obj ⦋n⦌) ⦋n⦌ = chain ⟨z.1, z.2.1⟩) :
    φ = lowChain z :=
  (existsUnique_lowChain z).choose_spec.2 φ h

/-- The diagonal simplex of pairs: each vertex with its second copy. -/
def diagonalPair (n : ℕ) : (pairs.{u} n : SSet.{u}).obj (op ⦋n⦌) :=
  ⟨(stdSimplex.objEquiv.symm (𝟙 _), stdSimplex.objEquiv.symm
    (show ⦋n⦌ ⟶ ⦋(edgewise.obj ⦋n⦌).len⦌ from AugmentedSimplexCategory.inr' ⦋n⦌ ⦋n⦌)),
    fun i => (leftCopy_lt_rightCopy (m := ⦋n⦌) i i).le⟩

/-- The chain of the diagonal is the identity. -/
lemma chain_diagonalPair (n : ℕ) : chain (diagonalPair.{u} n) = 𝟙 _ :=
  (eq_chain _ (fun _ => rfl) fun _ => rfl).symm

/-- The diagonal is natural. -/
lemma pairsMap_diagonalPair {m k : ℕ} (θ : ⦋m⦌ ⟶ ⦋k⦌) :
    (pairsMap θ).app _ (diagonalPair m) =
      (pairs k : SSet.{u}).map θ.op (diagonalPair k) := by
  refine Subtype.ext (Prod.ext ?_ ?_) <;> apply stdSimplex.objEquiv.injective
  · ext a : 3
    rfl
  · ext a : 3
    exact edgewise_map_rightCopy θ a

end SSet.TwistedArrow
