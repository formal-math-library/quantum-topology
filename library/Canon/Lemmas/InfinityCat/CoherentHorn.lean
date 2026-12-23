import Canon.InfinityCat.Simplices
import Canon.Lemmas.InfinityCat.CoherentChains
import Mathlib.AlgebraicTopology.SimplicialSet.HornColimits

/-!
# Horns of a coherent nerve as partial diagrams

A horn `Λ[n + 2, k]` in the coherent nerve of a simplicial category is a partial coherent
diagram indexed by `Fin (n + 3)`, defined on the chains of paths that avoid some element other
than `k`; a coherent diagram that extends it is a simplex that fills the horn.
-/

universe v u

open CategoryTheory Simplicial SimplicialCategory Opposite SSet

namespace CoherentNerve

variable {C : Type u} [Category.{v} C] [SimplicialCategory C]

/-- The monotone map between the copies in the universe `v` of `Fin (n + 2)` and
`Fin (n + 3)` that omits `c`. -/
abbrev faceMap (n : ℕ) (c : Fin (n + 3)) :
    ULift.{v} (Fin (n + 2)) →o ULift.{v} (Fin (n + 3)) :=
  (SimplexCategory.δ c).toOrderHom.uliftMap

/-- The map that omits `c` does not take the value `c`. -/
theorem faceMap_ne (n : ℕ) (c : Fin (n + 3)) (k : ULift.{v} (Fin (n + 2))) :
    faceMap n c k ≠ ULift.up c :=
  fun h => Fin.succAbove_ne c k.down (congrArg ULift.down h)

/-- The monotone map of `Fin (m + 1)` to itself that sends `x` to the element outside the set
`S` that is nearest to `x` among those between `x` and `k`, for an element `k` outside `S`: it
fixes the elements outside `S` and takes no value in `S`. -/
def skipTo {m : ℕ} (k : Fin (m + 1)) (S : Finset (Fin (m + 1))) (hk : k ∉ S) :
    Fin (m + 1) →o Fin (m + 1) where
  toFun x :=
    if h : x ≤ k then (Finset.univ.filter fun y => y ∉ S ∧ x ≤ y).min' ⟨k, by simp [hk, h]⟩
    else (Finset.univ.filter fun y => y ∉ S ∧ y ≤ x).max' ⟨k, by simp [hk, le_of_not_ge h]⟩
  monotone' x x' hxx' := by
    by_cases h : x ≤ k <;> by_cases h' : x' ≤ k
    · simp only [dif_pos h, dif_pos h']
      apply Finset.min'_subset
      intro y hy
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
      exact ⟨hy.1, hxx'.trans hy.2⟩
    · simp only [dif_pos h, dif_neg h']
      exact (Finset.min'_le _ k (by simp [hk, h])).trans
        (Finset.le_max' _ k (by simp [hk, le_of_not_ge h']))
    · exact absurd (hxx'.trans h') h
    · simp only [dif_neg h, dif_neg h']
      apply Finset.max'_subset
      intro y hy
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
      exact ⟨hy.1, hy.2.trans hxx'⟩

/-- No value of the map that skips `S` towards `k` lies in `S`. -/
theorem skipTo_notMem {m : ℕ} (k : Fin (m + 1)) (S : Finset (Fin (m + 1))) (hk : k ∉ S)
    (x : Fin (m + 1)) : skipTo k S hk x ∉ S := by
  by_cases h : x ≤ k
  · rw [show skipTo k S hk x = _ from dif_pos h]
    exact (Finset.mem_filter.1
      (Finset.min'_mem (Finset.univ.filter fun y => y ∉ S ∧ x ≤ y) _)).2.1
  · rw [show skipTo k S hk x = _ from dif_neg h]
    exact (Finset.mem_filter.1
      (Finset.max'_mem (Finset.univ.filter fun y => y ∉ S ∧ y ≤ x) _)).2.1

/-- The map that skips `S` towards `k` omits every element of `S`. -/
theorem skipTo_ne {m : ℕ} (k : Fin (m + 1)) (S : Finset (Fin (m + 1))) (hk : k ∉ S)
    {c : Fin (m + 1)} (hc : c ∈ S) (x : Fin (m + 1)) : skipTo k S hk x ≠ c :=
  fun h => skipTo_notMem k S hk x (h ▸ hc)

/-- The map that skips `S` towards `k` fixes the elements outside `S`. -/
theorem skipTo_of_notMem {m : ℕ} (k : Fin (m + 1)) (S : Finset (Fin (m + 1))) (hk : k ∉ S)
    {x : Fin (m + 1)} (hx : x ∉ S) : skipTo k S hk x = x := by
  by_cases h : x ≤ k
  · rw [show skipTo k S hk x = _ from dif_pos h]
    refine le_antisymm (Finset.min'_le _ x (by simp [hx])) ?_
    exact Finset.le_min' _ _ x fun _ hy => (Finset.mem_filter.1 hy).2.2
  · rw [show skipTo k S hk x = _ from dif_neg h]
    refine le_antisymm ?_ (Finset.le_max' _ x (by simp [hx]))
    exact Finset.max'_le _ _ x fun _ hy => (Finset.mem_filter.1 hy).2.2

/-- The simplex of the horn `Λ[n + 2, k]` given by a monotone map to `Fin (n + 3)` that omits
some `c ≠ k`. -/
def hornSimplex.{w} {n m : ℕ} (k : Fin (n + 3)) (e : ⦋m⦌ ⟶ ⦋n + 2⦌) (c : Fin (n + 3))
    (hc : c ≠ k) (he : ∀ i, e.toOrderHom i ≠ c) : (Λ[n + 2, k] : SSet.{w}).obj (op ⦋m⦌) :=
  ⟨stdSimplex.objEquiv.symm e, by
    rw [mem_horn_iff]
    intro h
    have h1 : c ∈ Set.range (stdSimplex.asOrderHom (stdSimplex.objEquiv.symm e)) ∪ {k} :=
      h ▸ Set.mem_univ c
    rcases h1 with ⟨i, hi⟩ | h1
    · exact he i hi
    · exact hc h1⟩

/-- The simplex of dimension `n + 2` of the coherent nerve that a horn `Λ[n + 2, k]` assigns to
the monotone map of `Fin (n + 3)` to itself that sends `c ≠ k` to its neighbour on the side of
`k` and fixes the other elements.  Its face opposite to the vertex `c` is the face of the horn
opposite to `c`, and its values on the chains that avoid `c` are those of the horn. -/
noncomputable def hornCollapse {n : ℕ} {k : Fin (n + 3)}
    (σ₀ : (Λ[n + 2, k] : SSet.{max u v}) ⟶ SimplicialNerve C) (c : Fin (n + 3)) (hc : c ≠ k) :
    EnrichedFunctor SSet.{v} (SimplicialThickening (ULift.{v} (Fin (n + 3)))) C :=
  σ₀.app (op ⦋n + 2⦌) (hornSimplex k
    (SimplexCategory.Hom.mk (skipTo k {c} (by simpa using hc.symm))) c hc
    (skipTo_ne k {c} (by simpa using hc.symm) (Finset.mem_singleton_self c)))

/-- The restriction of the collapsed simplex at `c` along a monotone map that omits `c` is the
value of the horn at the simplex given by this map. -/
theorem map_hornCollapse {n m : ℕ} {k : Fin (n + 3)}
    (σ₀ : (Λ[n + 2, k] : SSet.{max u v}) ⟶ SimplicialNerve C) (c : Fin (n + 3)) (hc : c ≠ k)
    (f : ⦋m⦌ ⟶ ⦋n + 2⦌) (hf : ∀ i, f.toOrderHom i ≠ c) :
    (SimplicialNerve C).map f.op (hornCollapse σ₀ c hc) =
      σ₀.app _ (hornSimplex k f c hc hf) := by
  have h := NatTrans.naturality_apply σ₀ f.op
    (hornSimplex k (SimplexCategory.Hom.mk (skipTo k {c} (by simpa using hc.symm))) c hc
      (skipTo_ne k {c} (by simpa using hc.symm) (Finset.mem_singleton_self c)))
  refine h.symm.trans (congrArg _ (Subtype.ext ?_))
  have hfG : f ≫ SimplexCategory.Hom.mk (skipTo k {c} (by simpa using hc.symm)) = f := by
    ext i : 3
    exact skipTo_of_notMem k {c} (by simpa using hc.symm) (by simpa using hf i)
  exact congrArg stdSimplex.objEquiv.symm hfG

/-- A simplex of a mapping object of a simplicial category, read as a simplex of the mapping
object between two objects equal to its source and its target. -/
def sCast {X Y X' Y' : C} (hX : X' = X) (hY : Y' = Y) {d : SimplexCategoryᵒᵖ}
    (p : (sHom X' Y').obj d) : (sHom X Y).obj d := by
  subst hX hY
  exact p

/-- A simplex of a mapping object and its transport along equalities of the source and the
target are the same simplex with source and target. -/
theorem mk_sCast {X Y X' Y' : C} (hX : X' = X) (hY : Y' = Y) {d : SimplexCategoryᵒᵖ}
    (p : (sHom X' Y').obj d) :
    (⟨X, Y, sCast hX hY p⟩ : Σ X Y : C, (sHom X Y).obj d) = ⟨X', Y', p⟩ := by
  subst hX hY
  rfl

/-- Transport along equalities of the source and the target commutes with the simplicial
operators of the mapping objects. -/
theorem sCast_map {X Y X' Y' : C} (hX : X' = X) (hY : Y' = Y) {d d' : SimplexCategoryᵒᵖ}
    (θ : d ⟶ d') (p : (sHom X' Y').obj d) :
    (sHom X Y).map θ (sCast hX hY p) = sCast hX hY ((sHom X' Y').map θ p) := by
  subst hX hY
  rfl

/-- The transport of an identity simplex along an equality of objects is an identity
simplex. -/
theorem sCast_sId {X X' : C} (hX : X' = X) (d : SimplexCategoryᵒᵖ) :
    sCast hX hX (sId X' d) = sId X d := by
  subst hX
  rfl

/-- The composite of two transported simplices is the transport of the composite. -/
theorem sComp_sCast {X Y Z X' Y' Z' : C} (hX : X' = X) (hY : Y' = Y) (hZ : Z' = Z)
    {d : SimplexCategoryᵒᵖ} (p : (sHom X' Y').obj d) (q : (sHom Y' Z').obj d) :
    sComp (sCast hX hY p) (sCast hY hZ q) = sCast hX hZ (sComp p q) := by
  subst hX hY hZ
  rfl

/-- Two simplices of mapping objects that are equal together with their sources and targets
have the same transport to a mapping object between two given objects. -/
theorem sCast_eq_of_sigma_eq {X Y X' Y' X'' Y'' : C} (hX : X' = X) (hY : Y' = Y)
    (hX' : X'' = X) (hY' : Y'' = Y) {d : SimplexCategoryᵒᵖ} (p : (sHom X' Y').obj d)
    (q : (sHom X'' Y'').obj d)
    (h : (⟨X', Y', p⟩ : Σ X Y : C, (sHom X Y).obj d) = ⟨X'', Y'', q⟩) :
    sCast hX hY p = sCast hX' hY' q := by
  subst hX hY hX'
  subst hY'
  have h1 := eq_of_heq (Sigma.mk.inj_iff.1 h).2
  exact eq_of_heq (Sigma.mk.inj_iff.1 h1).2

/-- The value of a simplicial functor from the simplicial thickening of a linear order on a
chain of paths given with its two ends, together with its source and target objects. -/
noncomputable def chainValue {J : Type v} [LinearOrder J]
    (x : EnrichedFunctor SSet.{v} (SimplicialThickening J) C) (d : SimplexCategoryᵒᵖ)
    (t : Σ a b : J, (Chains a b).obj d) : Σ X Y : C, (sHom X Y).obj d :=
  ⟨x.obj ⟨t.1⟩, x.obj ⟨t.2.1⟩, (x.map ⟨t.1⟩ ⟨t.2.1⟩).app d t.2.2⟩

/-- Two chains of paths with the same ends and the same sets are equal as chains given with
their ends. -/
theorem Chains.sigma_mk_eq {J : Type v} [LinearOrder J] {a b a' b' : J}
    {d : SimplexCategoryᵒᵖ} (s : (Chains a b).obj d) (t : (Chains a' b').obj d) (ha : a' = a)
    (hb : b' = b) (h : ∀ k, (t.obj k).I = (s.obj k).I) :
    (⟨a', b', t⟩ : Σ a b : J, (Chains a b).obj d) = ⟨a, b, s⟩ := by
  subst ha hb
  rw [Chains.ext h]

/-- The image of a chain of paths under a monotone map of the linear order to itself that
fixes all the elements of its paths is the chain itself, with the same ends. -/
theorem Chains.sigma_push_eq {J : Type v} [LinearOrder J] (g : J →o J) {a b : J}
    {d : SimplexCategoryᵒᵖ} (s : (Chains a b).obj d)
    (hg : ∀ k, ∀ x ∈ (s.obj k).I, g x = x) :
    (⟨g a, g b, Chains.push g s⟩ : Σ a b : J, (Chains a b).obj d) = ⟨a, b, s⟩ := by
  refine Chains.sigma_mk_eq s _ (hg 0 a (s.obj 0).left) (hg 0 b (s.obj 0).right) fun k => ?_
  rw [Chains.push_obj]
  exact (Set.image_congr (hg k)).trans (Set.image_id _)

/-- The ends of a chain of paths that avoids `c` are different from `c`. -/
theorem Chains.ne_of_mem_avoid {J : Type v} [LinearOrder J] {c a b : J}
    {d : SimplexCategoryᵒᵖ} {s : (Chains a b).obj d} (h : s ∈ (Chains.avoid c a b).obj d) :
    a ≠ c ∧ b ≠ c :=
  ⟨fun hac => h 0 (hac ▸ (s.obj 0).left), fun hbc => h 0 (hbc ▸ (s.obj 0).right)⟩

/-- The value on a chain of paths of the image of a simplex of the coherent nerve under a
simplicial operator is the value of the simplex on the image of the chain. -/
theorem chainValue_map {m m' : ℕ}
    (x : EnrichedFunctor SSet.{v} (SimplicialThickening (ULift.{v} (Fin (m + 1)))) C)
    (f : ⦋m'⦌ ⟶ ⦋m⦌) (d : SimplexCategoryᵒᵖ) {i j : ULift.{v} (Fin (m' + 1))}
    (s : (Chains i j).obj d) :
    chainValue ((SimplicialNerve C).map f.op x) d ⟨i, j, s⟩ =
      chainValue x d ⟨f.toOrderHom.uliftMap i, f.toOrderHom.uliftMap j,
        Chains.push f.toOrderHom.uliftMap s⟩ := by
  change chainValue ((SimplicialThickening.functor f.toOrderHom.uliftMap).comp SSet x) d
    ⟨i, j, s⟩ = _
  rfl

/-- On a chain of paths that avoids both `c` and `c'`, the collapsed simplices at `c` and at
`c'` of a horn of the coherent nerve take the same value, with the same source and target. -/
theorem chainValue_hornCollapse_congr {n : ℕ} {k : Fin (n + 3)}
    (σ₀ : (Λ[n + 2, k] : SSet.{max u v}) ⟶ SimplicialNerve C) (c c' : Fin (n + 3))
    (hc : c ≠ k) (hc' : c' ≠ k) {a b : ULift.{v} (Fin (n + 3))} {d : SimplexCategoryᵒᵖ}
    (s : (Chains a b).obj d) (h : s ∈ (Chains.avoid (ULift.up c) a b).obj d)
    (h' : s ∈ (Chains.avoid (ULift.up c') a b).obj d) :
    chainValue (hornCollapse σ₀ c hc) d ⟨a, b, s⟩ =
      chainValue (hornCollapse σ₀ c' hc') d ⟨a, b, s⟩ := by
  have hk : k ∉ ({c, c'} : Finset (Fin (n + 3))) := by
    simp [hc.symm, hc'.symm]
  let e : ⦋n + 2⦌ ⟶ ⦋n + 2⦌ := SimplexCategory.Hom.mk (skipTo k {c, c'} hk)
  have he : ∀ i, e.toOrderHom i ≠ c := skipTo_ne k {c, c'} hk (Finset.mem_insert_self c {c'})
  have he' : ∀ i, e.toOrderHom i ≠ c' :=
    skipTo_ne k {c, c'} hk (Finset.mem_insert_of_mem (Finset.mem_singleton_self c'))
  have key : (⟨e.toOrderHom.uliftMap a, e.toOrderHom.uliftMap b,
      Chains.push e.toOrderHom.uliftMap s⟩ : Σ a b : ULift.{v} (Fin (n + 3)),
        (Chains a b).obj d) = ⟨a, b, s⟩ :=
    Chains.sigma_push_eq _ s fun i x hx => by
      apply ULift.ext
      refine skipTo_of_notMem k {c, c'} hk ?_
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨fun hxc => h i (by rwa [← show x = ULift.up c from ULift.ext _ _ hxc]),
        fun hxc => h' i (by rwa [← show x = ULift.up c' from ULift.ext _ _ hxc])⟩
  have e1 : ∀ (c₁ : Fin (n + 3)) (hc₁ : c₁ ≠ k) (he₁ : ∀ i, e.toOrderHom i ≠ c₁),
      chainValue (hornCollapse σ₀ c₁ hc₁) d ⟨a, b, s⟩ =
        chainValue (σ₀.app _ (hornSimplex k e c₁ hc₁ he₁)) d ⟨a, b, s⟩ := by
    intro c₁ hc₁ he₁
    rw [← map_hornCollapse σ₀ c₁ hc₁ e he₁, chainValue_map, key]
  exact (e1 c hc he).trans (e1 c' hc' he').symm

/-- The object at the vertex `a` of a horn `Λ[n + 2, k]` of the coherent nerve. -/
noncomputable def hornObj {n : ℕ} {k : Fin (n + 3)}
    (σ₀ : (Λ[n + 2, k] : SSet.{max u v}) ⟶ SimplicialNerve C) (a : ULift.{v} (Fin (n + 3))) :
    C :=
  EnrichedFunctor.obj (σ₀.app (op ⦋0⦌) (horn.const n k a.down (op ⦋0⦌))) ⟨ULift.up 0⟩

/-- The collapsed simplex at `c` of a horn of the coherent nerve has the object of the horn at
every vertex other than `c`. -/
theorem hornCollapse_obj {n : ℕ} {k : Fin (n + 3)}
    (σ₀ : (Λ[n + 2, k] : SSet.{max u v}) ⟶ SimplicialNerve C) (c : Fin (n + 3)) (hc : c ≠ k)
    (a : ULift.{v} (Fin (n + 3))) (hac : a ≠ ULift.up c) :
    (hornCollapse σ₀ c hc).obj ⟨a⟩ = hornObj σ₀ a := by
  have hac' : a.down ≠ c := fun h => hac (ULift.ext _ _ h)
  have h := map_hornCollapse σ₀ c hc (SimplexCategory.const ⦋0⦌ ⦋n + 2⦌ a.down) fun _ => hac'
  exact congrArg (fun x : EnrichedFunctor SSet.{v}
    (SimplicialThickening (ULift.{v} (Fin 1))) C => x.obj ⟨ULift.up 0⟩) h

/-- The partial coherent diagram of a horn `Λ[n + 2, k]` of the coherent nerve: its value on
a chain of paths that avoids `c ≠ k` is the value of the collapsed simplex at `c`. -/
noncomputable def HornDiagram.ofHorn {n : ℕ} {k : Fin (n + 3)}
    (σ₀ : (Λ[n + 2, k] : SSet.{max u v}) ⟶ SimplicialNerve C) :
    HornDiagram (ULift.up k) (hornObj σ₀) where
  app a b d s c hc h :=
    sCast (hornCollapse_obj σ₀ c.down (fun h0 => hc (ULift.ext _ _ h0)) a
        (Chains.ne_of_mem_avoid h).1)
      (hornCollapse_obj σ₀ c.down (fun h0 => hc (ULift.ext _ _ h0)) b
        (Chains.ne_of_mem_avoid h).2)
      (((hornCollapse σ₀ c.down (fun h0 => hc (ULift.ext _ _ h0))).map ⟨a⟩ ⟨b⟩).app d s)
  app_congr _ _ _ s c c' hc hc' h h' :=
    sCast_eq_of_sigma_eq _ _ _ _ _ _
      (chainValue_hornCollapse_congr σ₀ c.down c'.down (fun h0 => hc (ULift.ext _ _ h0))
        (fun h0 => hc' (ULift.ext _ _ h0)) s h h')
  app_map a b _ _ θ s c hc _ :=
    (congrArg (sCast _ _) (NatTrans.naturality_apply
      ((hornCollapse σ₀ c.down (fun h0 => hc (ULift.ext _ _ h0))).map ⟨a⟩ ⟨b⟩) θ s)).trans
      (sCast_map _ _ θ _).symm
  app_id a d c hc _ :=
    (congrArg (sCast _ _) (congrArg (fun φ => φ.app d PUnit.unit)
      ((hornCollapse σ₀ c.down (fun h0 => hc (ULift.ext _ _ h0))).map_id ⟨a⟩))).trans
      (sCast_sId _ d)
  app_comp a e b d s t c hc _ _ _ :=
    (congrArg (sCast _ _) (congrArg
      (fun φ : (MonoidalCategoryStruct.tensorObj (Chains a e) (Chains e b) : SSet.{v}) ⟶ _ =>
        φ.app d (show (MonoidalCategoryStruct.tensorObj (Chains a e) (Chains e b) :
          SSet.{v}).obj d from (s, t)))
      ((hornCollapse σ₀ c.down (fun h0 => hc (ULift.ext _ _ h0))).map_comp ⟨a⟩ ⟨e⟩ ⟨b⟩))).trans
      (sComp_sCast _ _ _ _ _).symm

/-- A horn `Λ[n + 2, k]` of the coherent nerve of `C`, with any missing face, is a partial
coherent diagram: there are objects `obj a` and a partial diagram on the chains of paths that
avoid some element other than `k` whose restriction along the map that omits `c` is the face of
the horn opposite to the vertex `c`, for every `c ≠ k`. -/
theorem exists_hornDiagram {n : ℕ} (k : Fin (n + 3))
    (σ₀ : (Λ[n + 2, k] : SSet.{max u v}) ⟶ SimplicialNerve C) :
    ∃ (obj : ULift.{v} (Fin (n + 3)) → C) (P : HornDiagram (ULift.up k) obj),
      ∀ (c : Fin (n + 3)) (hc : c ≠ k),
        P.IsFace (faceMap n c) (ULift.up c) (fun h => hc (congrArg ULift.down h))
          (faceMap_ne n c) (σ₀.app _ (horn.face k c hc)) := by
  refine ⟨hornObj σ₀, HornDiagram.ofHorn σ₀, fun c hc i j d s => ?_⟩
  refine (mk_sCast _ _ _).trans ?_
  have h := map_hornCollapse σ₀ c hc (SimplexCategory.δ c) fun l => Fin.succAbove_ne c l
  exact (chainValue_map (hornCollapse σ₀ c hc) (SimplexCategory.δ c) d s).symm.trans
    (congrArg (fun x => chainValue x d ⟨i, j, s⟩) h)

/-- Two simplicial functors are equal when they take the same value, together with its source and
target objects, on every simplex of every mapping object. -/
theorem enrichedFunctor_ext_of_sigma {K : Type*} [Category.{v} K] [SimplicialCategory K]
    {S T : EnrichedFunctor SSet.{v} K C}
    (h : ∀ (i j : K) (d : SimplexCategoryᵒᵖ) (s : (sHom i j).obj d),
      (⟨S.obj i, S.obj j, (S.map i j).app d s⟩ : Σ X Y : C, (sHom X Y).obj d) =
        ⟨T.obj i, T.obj j, (T.map i j).app d s⟩) : S = T := by
  match S, T with
  | .mk S_obj S_map _ _, .mk T_obj T_map _ _ =>
    obtain rfl : S_obj = T_obj := funext fun i =>
      congrArg Sigma.fst (h i i (op ⦋0⦌) ((eId SSet i).app _ PUnit.unit))
    congr
    ext i j d s
    have h1 := h i j d s
    simp only [Sigma.mk.injEq, heq_eq_eq, true_and] at h1
    exact h1

/-- The value of the map classified by a simplex `x` of a simplicial set on the face of a horn
opposite to the vertex `c` is the face of `x` opposite to `c`. -/
theorem ι_comp_yonedaEquiv_symm_app_face {X : SSet.{u}} {n : ℕ} (k c : Fin (n + 2)) (hc : c ≠ k)
    (x : X _⦋n + 1⦌) :
    (Λ[n + 1, k].ι ≫ SSet.yonedaEquiv.symm x).app _ (horn.face k c hc) =
      X.map (SimplexCategory.δ c).op x := by
  rw [← horn.yonedaEquiv_ι, ← SSet.yonedaEquiv_comp, horn.ι_ι_assoc]
  exact (congrArg SSet.yonedaEquiv (SSet.yonedaEquiv_symm_naturality_left _ x)).trans
    (Equiv.apply_symm_apply _ _)

/-- A coherent diagram that extends the partial diagram of a horn `Λ[n + 2, k]` of the coherent
nerve, whichever face is missing, is a simplex that fills the horn: the two maps out of the horn
agree on every face, where both are the restriction of the diagram along the map that omits a
vertex. -/
theorem ι_comp_yonedaEquiv_symm_toFunctor {n : ℕ} (k : Fin (n + 3))
    (σ₀ : (Λ[n + 2, k] : SSet.{max u v}) ⟶ SimplicialNerve C)
    {obj : ULift.{v} (Fin (n + 3)) → C} (P : HornDiagram (ULift.up k) obj)
    (hP : ∀ (c : Fin (n + 3)) (hc : c ≠ k),
      P.IsFace (faceMap n c) (ULift.up c) (fun h => hc (congrArg ULift.down h))
        (faceMap_ne n c) (σ₀.app _ (horn.face k c hc)))
    (F : Diagram obj) (hF : F.Extends P) :
    Λ[n + 2, k].ι ≫ SSet.yonedaEquiv.symm (F.toFunctor : (SimplicialNerve C) _⦋n + 2⦌) = σ₀ := by
  refine horn.hom_ext _ _ fun c hc => ?_
  refine (ι_comp_yonedaEquiv_symm_app_face (X := SimplicialNerve C) k c hc _).trans ?_
  refine enrichedFunctor_ext_of_sigma fun i j d s => ?_
  refine Eq.trans ?_ (hP c hc i.as j.as d s)
  rw [← hF]
  rfl

/-- If the restriction of a partial diagram along a monotone map `f` is a simplicial functor
`x`, then the value of the partial diagram on a chain of paths whose sets are the images under
`f` of the sets of a chain `s` is the value of `x` on `s`, with the same source and target. -/
theorem HornDiagram.IsFace.sigma_eq {J K : Type v} [LinearOrder J] [LinearOrder K] {z : J}
    {obj : J → C} {P : HornDiagram z obj} {f : K →o J} {c : J} {hc : c ≠ z}
    {hf : ∀ k, f k ≠ c} {x : EnrichedFunctor SSet.{v} (SimplicialThickening K) C}
    (hx : P.IsFace f c hc hf x) {i j : K} {a b : J} (ha : f i = a) (hb : f j = b)
    {d : SimplexCategoryᵒᵖ} (s : (Chains i j).obj d) (t : (Chains a b).obj d)
    (hst : ∀ k, (t.obj k).I = f '' (s.obj k).I) (ht : t ∈ (Chains.avoid c a b).obj d) :
    (⟨obj a, obj b, P.app a b d t c hc ht⟩ : Σ X Y : C, (sHom X Y).obj d) =
      ⟨x.obj ⟨i⟩, x.obj ⟨j⟩, (x.map ⟨i⟩ ⟨j⟩).app d s⟩ := by
  subst ha hb
  obtain rfl : t = Chains.push f s := Chains.ext hst
  exact hx i j d s

/-- The edge between two vertices `i ≤ j` of a simplex of the coherent nerve: its value at the
path from `0` to `1` is the value of the simplex at the chain of dimension `0` that consists of
the path from `i` to `j` without intermediate vertex, with the same source and target. -/
theorem sigma_underlying_map_mkOfLe {m : ℕ}
    (x : EnrichedFunctor SSet.{v} (SimplicialThickening (ULift.{v} (Fin (m + 1)))) C)
    (i j : Fin (m + 1)) (hij : i ≤ j)
    (hij' : (ULift.up i : ULift.{v} (Fin (m + 1))) ≤ ULift.up j) :
    (⟨_, _, (underlying ((SimplicialNerve C).map (SimplexCategory.mkOfLe i j hij).op x)).map
        (edgePath (ULift.up (0 : Fin 2)) (ULift.up 1) (Fin.zero_le _))⟩ : Σ X Y : C, X ⟶ Y) =
      ⟨x.obj ⟨ULift.up i⟩, x.obj ⟨ULift.up j⟩, (homEquiv' _ _).symm
        ((x.map ⟨ULift.up i⟩ ⟨ULift.up j⟩).app (op ⦋0⦌)
          (Chains.edge (ULift.up i) (ULift.up j) hij' (op ⦋0⦌)))⟩ := by
  change (⟨x.obj ⟨ULift.up i⟩, x.obj ⟨ULift.up j⟩, (underlying ((SimplicialThickening.functor
    (SimplexCategory.mkOfLe i j hij).toOrderHom.uliftMap).comp SSet x)).map
      (edgePath (ULift.up (0 : Fin 2)) (ULift.up 1) (Fin.zero_le _))⟩ : Σ X Y : C, X ⟶ Y) = _
  rw [underlying_comp_map, underlying_functor_map_edgePath]
  refine congrArg (fun f : x.obj ⟨ULift.up i⟩ ⟶ x.obj ⟨ULift.up j⟩ =>
    (⟨_, _, f⟩ : Σ X Y : C, X ⟶ Y)) ?_
  refine (underlying_map x (edgePath (ULift.up i) (ULift.up j) hij')).trans ?_
  exact congrArg (fun s => (homEquiv' _ _).symm
    ((x.map ⟨ULift.up i⟩ ⟨ULift.up j⟩).app (op ⦋0⦌) s)) (ComposableArrows.ext₀ rfl)

/-- The map that omits `2` sends `0` to `0`. -/
theorem succAbove_two_zero (n : ℕ) : (2 : Fin (n + 3)).succAbove (0 : Fin (n + 2)) = 0 := by
  rw [Fin.succAbove_of_castSucc_lt _ _ (Fin.lt_def.2 (by
    rw [Fin.val_two, Fin.val_castSucc, Fin.val_zero]; exact Nat.zero_lt_two))]
  rfl

/-- The map that omits `2` sends `1` to `1`. -/
theorem succAbove_two_one (n : ℕ) : (2 : Fin (n + 3)).succAbove (1 : Fin (n + 2)) = 1 := by
  rw [Fin.succAbove_of_castSucc_lt _ _ (Fin.lt_def.2 (by
    rw [Fin.val_two, Fin.val_castSucc, Fin.val_one]; exact Nat.one_lt_two))]
  rfl

/-- The edge from `0` to `1` of the face opposite to the vertex `2` of the horn `Λ[n + 2, 0]`
is the initial edge of the horn. -/
theorem map_mkOfLe_face_two.{w} (n : ℕ) (h2 : (2 : Fin (n + 3)) ≠ 0) :
    (Λ[n + 2, 0] : SSet.{w}).map
      (SimplexCategory.mkOfLe (0 : Fin (n + 2)) 1 (Fin.zero_le _)).op (horn.face 0 2 h2) =
      InfinityCat.hornInitialEdge n := by
  apply Subtype.ext
  apply stdSimplex.objEquiv.injective
  ext i
  fin_cases i
  · rfl
  · exact congrArg Fin.val (succAbove_two_one n)

/-- The edge from the vertex `0` to the vertex `1` of a horn `Λ[n + 2, 0]` of the coherent
nerve is the value of its partial diagram on the path from `0` to `1`. -/
theorem hornDiagram_app_edge {n : ℕ}
    (σ₀ : (Λ[n + 2, 0] : SSet.{max u v}) ⟶ SimplicialNerve C)
    {obj : ULift.{v} (Fin (n + 3)) → C} (P : HornDiagram (ULift.up 0) obj)
    (hP : ∀ (c : Fin (n + 3)) (hc : c ≠ 0),
      P.IsFace (faceMap n c) (ULift.up c) (fun h => hc (congrArg ULift.down h))
        (faceMap_ne n c) (σ₀.app _ (horn.face 0 c hc)))
    (h01 : (ULift.up (0 : Fin (n + 3)) : ULift.{v} (Fin (n + 3))) ≤ ULift.up 1)
    (c : ULift.{v} (Fin (n + 3))) (hc : c ≠ ULift.up 0)
    (h : Chains.edge (ULift.up (0 : Fin (n + 3))) (ULift.up 1) h01 (op ⦋0⦌) ∈
      (Chains.avoid c (ULift.up 0) (ULift.up 1)).obj (op ⦋0⦌)) :
    (⟨obj (ULift.up 0), obj (ULift.up 1), (homEquiv' (obj (ULift.up 0)) (obj (ULift.up 1))).symm
        (P.app (ULift.up 0) (ULift.up 1) (op ⦋0⦌)
          (Chains.edge (ULift.up (0 : Fin (n + 3))) (ULift.up 1) h01 (op ⦋0⦌)) c hc h)⟩ :
          Σ X Y : C, X ⟶ Y) =
      ⟨_, _, (underlying (σ₀.app _ (InfinityCat.hornInitialEdge n))).map
        (edgePath (ULift.up (0 : Fin 2)) (ULift.up 1) (Fin.zero_le _))⟩ := by
  have h2 : (2 : Fin (n + 3)) ≠ 0 :=
    Fin.ne_of_val_ne (by rw [Fin.val_two, Fin.val_zero]; exact two_ne_zero)
  have h21 : (2 : Fin (n + 3)) ≠ 1 :=
    Fin.ne_of_val_ne (by rw [Fin.val_two, Fin.val_one]; exact Nat.succ_ne_self 1)
  have hc2 : (ULift.up (2 : Fin (n + 3)) : ULift.{v} (Fin (n + 3))) ≠ ULift.up 0 :=
    fun h0 => h2 (congrArg ULift.down h0)
  have hav : Chains.edge (ULift.up (0 : Fin (n + 3))) (ULift.up 1) h01 (op ⦋0⦌) ∈
      (Chains.avoid (ULift.up 2) (ULift.up 0) (ULift.up 1)).obj (op ⦋0⦌) := by
    rintro k (hk | hk)
    · exact h2 (congrArg ULift.down hk)
    · exact h21 (congrArg ULift.down hk)
  rw [P.app_congr _ _ _ _ c (ULift.up 2) hc hc2 h hav]
  have key := HornDiagram.IsFace.sigma_eq (hP 2 h2) (i := ULift.up 0) (j := ULift.up 1)
    (a := ULift.up 0) (b := ULift.up 1) (congrArg ULift.up (succAbove_two_zero n))
    (congrArg ULift.up (succAbove_two_one n))
    (Chains.edge (ULift.up (0 : Fin (n + 2))) (ULift.up 1) (Fin.zero_le _) (op ⦋0⦌))
    (Chains.edge (ULift.up (0 : Fin (n + 3))) (ULift.up 1) h01 (op ⦋0⦌))
    (fun k => by
      rw [Chains.edge_obj, Chains.edge_obj, Set.image_pair]
      exact congrArg₂ (fun a b : ULift.{v} (Fin (n + 3)) => ({a, b} : Set _))
        (congrArg ULift.up (succAbove_two_zero n)).symm
        (congrArg ULift.up (succAbove_two_one n)).symm) hav
  have e1 : σ₀.app _ (InfinityCat.hornInitialEdge n) =
      (SimplicialNerve C).map (SimplexCategory.mkOfLe (0 : Fin (n + 2)) 1 (Fin.zero_le _)).op
        (σ₀.app _ (horn.face 0 2 h2)) := by
    rw [← map_mkOfLe_face_two n h2]
    exact NatTrans.naturality_apply σ₀ _ _
  rw [e1]
  exact (congrArg (fun p : Σ X Y : C, (sHom X Y).obj (op ⦋0⦌) =>
    (⟨p.1, p.2.1, (homEquiv' p.1 p.2.1).symm p.2.2⟩ : Σ X Y : C, X ⟶ Y)) key).trans
    (sigma_underlying_map_mkOfLe (σ₀.app _ (horn.face 0 2 h2)) 0 1 (Fin.zero_le _)
      (Fin.zero_le _)).symm

end CoherentNerve
