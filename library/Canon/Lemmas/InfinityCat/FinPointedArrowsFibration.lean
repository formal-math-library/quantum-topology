import Canon.AlgebraicTopology.Quasicategory.Operad.Basic
import Canon.Lemmas.InfinityCat.FinPointedArrows

/-!
# Isomorphisms, isofibrations and ∞-operads among the wide subcategories of `Fin∗`

For a class `W` of maps of finite pointed sets, `SSet.arrowsSubcomplex W` is the simplicial subset
of `N(Fin∗)` of the simplices all of whose arrows lie in `W`. This file adds to
`Canon.Lemmas.InfinityCat.FinPointedArrows`:

* `SSet.isIso_of_isInvertibleEdge_finPointedNerve`: an invertible edge of `N(Fin∗)` is the edge of
  an isomorphism;
* `SSet.arrowsSubcomplex.isInvertibleEdge_of_isIso`: the edge of an isomorphism is invertible in
  `arrowsSubcomplex W` as soon as the isomorphism and its inverse lie in `W`;
* `SSet.arrowsSubcomplex.isIsofibration_ι`, `SSet.arrowsSubcomplex.isIsofibration_homOfLE`: the
  inclusion of `arrowsSubcomplex W` into `N(Fin∗)`, or into a larger `arrowsSubcomplex W'`, is an
  isofibration when `W` contains the identities and the isomorphisms and is closed under
  composition;
* `SSet.arrowsSubcomplex.isInfinityOperad_ι`: `arrowsSubcomplex W` is an ∞-operad when `W`
  contains the inert maps, can be cancelled along them and satisfies the Segal condition; in
  particular the inert maps themselves form one (`isInfinityOperad_ι_inert`).
-/

universe u

open CategoryTheory Simplicial Opposite

noncomputable section

namespace CategoryTheory.FinPointed

/-- Isomorphisms of `Fin∗` are inert. -/
theorem inert_of_isIso {a b : FinPointed} (f : a ⟶ b) [IsIso f] : inert f := by
  intro j
  refine ⟨(inv f).hom.toFun (some j), ?_, fun i hi => ?_⟩
  · change (inv f ≫ f).hom.toFun (some j) = some j
    rw [IsIso.inv_hom_id]
    rfl
  · have h : (f ≫ inv f).hom.toFun i = i := by
      rw [IsIso.hom_inv_id]
      rfl
    rw [← h]
    change (inv f).hom.toFun (f.hom.toFun i) = _
    rw [hi]

end CategoryTheory.FinPointed

namespace SSet

/-- Two equal edges of the nerve of `Fin∗` have the same source, target and map. -/
theorem sigma_eq_of_mk₁_eq {a b a' b' : FinPointed} {f : a ⟶ b} {f' : a' ⟶ b'}
    (h : ComposableArrows.mk₁ f = ComposableArrows.mk₁ f') :
    (⟨a, b, f⟩ : Σ a b : FinPointed, (a ⟶ b)) = ⟨a', b', f'⟩ :=
  congrArg (fun F : ComposableArrows FinPointed 1 =>
    (⟨F.left, F.right, F.hom⟩ : Σ a b : FinPointed, (a ⟶ b))) h

/-- An invertible edge of `N(Fin∗)` is the edge of an isomorphism of finite pointed sets. -/
theorem isIso_of_isInvertibleEdge_finPointedNerve (e : finPointedNerve.{u} _⦋1⦌)
    (h : finPointedNerve.{u}.IsInvertibleEdge e) : IsIso e.down.hom := by
  obtain ⟨I⟩ := h
  obtain ⟨s₁, g, s₂, a₂, a₀, a₁, b₂, b₀, b₁⟩ : ∃ (s₁ : finPointedNerve.{u} _⦋2⦌)
      (g : finPointedNerve.{u} _⦋1⦌) (s₂ : finPointedNerve.{u} _⦋2⦌),
      finPointedNerve.δ 2 s₁ = e ∧ finPointedNerve.δ 0 s₁ = g ∧
      finPointedNerve.δ 1 s₁ = finPointedNerve.σ 0 (finPointedNerve.δ 1 e) ∧
      finPointedNerve.δ 2 s₂ = g ∧ finPointedNerve.δ 0 s₂ = e ∧
      finPointedNerve.δ 1 s₂ = finPointedNerve.σ 0 (finPointedNerve.δ 0 e) :=
    ⟨I.homInvId.simplex, I.inv.edge, I.invHomId.simplex, I.homInvId.d₂, I.homInvId.d₀,
      I.homInvId.d₁, I.invHomId.d₂, I.invHomId.d₀, I.invHomId.d₁⟩
  clear I
  obtain ⟨e⟩ := e
  obtain ⟨g⟩ := g
  obtain ⟨s₁⟩ := s₁
  obtain ⟨s₂⟩ := s₂
  obtain ⟨X₀, X₁, X₂, f, k, rfl⟩ := ComposableArrows.mk₂_surjective s₁
  obtain ⟨Y₀, Y₁, Y₂, k', f', rfl⟩ := ComposableArrows.mk₂_surjective s₂
  obtain rfl : ComposableArrows.mk₁ f = e :=
    (nerve.δ₂_mk₂_eq f k).symm.trans (congrArg ULift.down a₂)
  obtain rfl : ComposableArrows.mk₁ k = g :=
    (nerve.δ₀_mk₂_eq f k).symm.trans (congrArg ULift.down a₀)
  have c₂ : ComposableArrows.mk₁ k' = ComposableArrows.mk₁ k :=
    (nerve.δ₂_mk₂_eq k' f').symm.trans (congrArg ULift.down b₂)
  have c₀ : ComposableArrows.mk₁ f' = ComposableArrows.mk₁ f :=
    (nerve.δ₀_mk₂_eq k' f').symm.trans (congrArg ULift.down b₀)
  obtain ⟨rfl, h⟩ := Sigma.mk.inj_iff.1 (sigma_eq_of_mk₁_eq c₂)
  obtain ⟨rfl, h⟩ := Sigma.mk.inj_iff.1 (eq_of_heq h)
  obtain rfl := eq_of_heq h
  obtain ⟨rfl, h⟩ := Sigma.mk.inj_iff.1 (sigma_eq_of_mk₁_eq c₀)
  obtain ⟨rfl, h⟩ := Sigma.mk.inj_iff.1 (eq_of_heq h)
  obtain rfl := eq_of_heq h
  have hs : (nerve FinPointed).δ 1 (ComposableArrows.mk₁ f') = ComposableArrows.mk₀ Y₁ :=
    ComposableArrows.ext₀ rfl
  have ht : (nerve FinPointed).δ 0 (ComposableArrows.mk₁ f') = ComposableArrows.mk₀ Y₂ :=
    ComposableArrows.ext₀ rfl
  have a₁' : ComposableArrows.mk₁ (f' ≫ k') = ComposableArrows.mk₁ (𝟙 Y₁) :=
    (nerve.δ₁_mk₂_eq f' k').symm.trans ((congrArg ULift.down a₁).trans
      ((congrArg ((nerve FinPointed).σ 0) hs).trans (nerve.σ₀_mk₀_eq Y₁)))
  have b₁' : ComposableArrows.mk₁ (k' ≫ f') = ComposableArrows.mk₁ (𝟙 Y₂) :=
    (nerve.δ₁_mk₂_eq k' f').symm.trans ((congrArg ULift.down b₁).trans
      ((congrArg ((nerve FinPointed).σ 0) ht).trans (nerve.σ₀_mk₀_eq Y₂)))
  exact ⟨⟨k', arrowsSubcomplex.mk₁_inj a₁', arrowsSubcomplex.mk₁_inj b₁'⟩⟩

namespace arrowsSubcomplex

variable {W : MorphismProperty FinPointed}

/-- A larger class of maps cuts out a larger simplicial subset of `N(Fin∗)`. -/
theorem mono {W' : MorphismProperty FinPointed}
    (h : ∀ {a b : FinPointed} (f : a ⟶ b), W f → W' f) :
    arrowsSubcomplex.{u} W ≤ arrowsSubcomplex W' :=
  fun _ _ hs i j hij => h _ (hs i j hij)

/-- In `arrowsSubcomplex W` the edge of an isomorphism `f` of `Fin∗` is invertible as soon as `f`
and its inverse lie in `W`: the inverse edge is the edge of `f⁻¹`, and the two 2-simplices are
those of the composable pairs `(f, f⁻¹)` and `(f⁻¹, f)`. -/
theorem isInvertibleEdge_of_isIso (hid : ∀ a : FinPointed, W (𝟙 a)) {a b : FinPointed}
    (f : a ⟶ b) [IsIso f] (hf : W f) (hf' : W (inv f))
    (e : (arrowsSubcomplex.{u} W : SSet.{u}) _⦋1⦌)
    (he : e.1 = ULift.up (ComposableArrows.mk₁ f)) :
    (arrowsSubcomplex.{u} W : SSet.{u}).IsInvertibleEdge e := by
  obtain ⟨e, hmem⟩ := e
  change e = _ at he
  subst he
  have hs : (nerve FinPointed).δ 1 (ComposableArrows.mk₁ f) = ComposableArrows.mk₀ a :=
    ComposableArrows.ext₀ rfl
  have ht : (nerve FinPointed).δ 0 (ComposableArrows.mk₁ f) = ComposableArrows.mk₀ b :=
    ComposableArrows.ext₀ rfl
  let g : (arrowsSubcomplex.{u} W : SSet.{u}) _⦋1⦌ :=
    ⟨ULift.up (ComposableArrows.mk₁ (inv f)), (mem_one_iff hid _).2 hf'⟩
  let s₁ : (arrowsSubcomplex.{u} W : SSet.{u}) _⦋2⦌ :=
    ⟨ULift.up (ComposableArrows.mk₂ f (inv f)), mem_two hid hf hf' (by
      change W (f ≫ inv f)
      rw [IsIso.hom_inv_id]
      exact hid a)⟩
  let s₂ : (arrowsSubcomplex.{u} W : SSet.{u}) _⦋2⦌ :=
    ⟨ULift.up (ComposableArrows.mk₂ (inv f) f), mem_two hid hf' hf (by
      change W (inv f ≫ f)
      rw [IsIso.inv_hom_id]
      exact hid b)⟩
  refine ⟨{ inv := Edge.mk g (Subtype.ext (ULift.ext _ _ (ComposableArrows.ext₀ rfl)))
              (Subtype.ext (ULift.ext _ _ (ComposableArrows.ext₀ rfl)))
            homInvId := Edge.CompStruct.mk s₁
              (Subtype.ext (congrArg ULift.up (nerve.δ₂_mk₂_eq f (inv f))))
              (Subtype.ext (congrArg ULift.up (nerve.δ₀_mk₂_eq f (inv f))))
              (Subtype.ext (congrArg ULift.up ?_))
            invHomId := Edge.CompStruct.mk s₂
              (Subtype.ext (congrArg ULift.up (nerve.δ₂_mk₂_eq (inv f) f)))
              (Subtype.ext (congrArg ULift.up (nerve.δ₀_mk₂_eq (inv f) f)))
              (Subtype.ext (congrArg ULift.up ?_)) }⟩
  · refine (nerve.δ₁_mk₂_eq f (inv f)).trans ?_
    rw [IsIso.hom_inv_id]
    exact ((congrArg ((nerve FinPointed).σ 0) hs).trans (nerve.σ₀_mk₀_eq a)).symm
  · refine (nerve.δ₁_mk₂_eq (inv f) f).trans ?_
    rw [IsIso.inv_hom_id]
    exact ((congrArg ((nerve FinPointed).σ 0) ht).trans (nerve.σ₀_mk₀_eq b)).symm

/-- An invertible edge of `N(Fin∗)` lifts to an invertible edge of `arrowsSubcomplex W`, if `W`
contains the identities and the isomorphisms. -/
theorem exists_isInvertibleEdge (hid : ∀ a : FinPointed, W (𝟙 a))
    (hiso : ∀ {a b : FinPointed} (f : a ⟶ b), IsIso f → W f) (e : finPointedNerve.{u} _⦋1⦌)
    (h : finPointedNerve.{u}.IsInvertibleEdge e) :
    ∃ e' : (arrowsSubcomplex.{u} W : SSet.{u}) _⦋1⦌, e'.1 = e ∧
      (arrowsSubcomplex.{u} W : SSet.{u}).IsInvertibleEdge e' := by
  have hi : IsIso e.down.hom := isIso_of_isInvertibleEdge_finPointedNerve e h
  have he : e = ULift.up (ComposableArrows.mk₁ e.down.hom) :=
    ULift.ext _ _ (ComposableArrows.ext₁ rfl rfl (by simp; rfl))
  exact ⟨⟨e, (mem_one_iff hid e).2 (hiso _ hi)⟩, rfl,
    isInvertibleEdge_of_isIso hid e.down.hom (hiso _ hi) (hiso _ inferInstance) _ he⟩

/-- The inclusion of `arrowsSubcomplex W` into `N(Fin∗)` is an isofibration, if `W` contains the
identities and the isomorphisms and is closed under composition. -/
theorem isIsofibration_ι (hid : ∀ a : FinPointed, W (𝟙 a))
    (hcomp : ∀ {a b c : FinPointed} (f : a ⟶ b) (g : b ⟶ c), W f → W g → W (f ≫ g))
    (hiso : ∀ {a b : FinPointed} (f : a ⟶ b), IsIso f → W f) :
    IsIsofibration (arrowsSubcomplex.{u} W).ι := by
  refine ⟨innerFibrations_ι hid hcomp, fun x e he hinv => ?_⟩
  obtain ⟨e', rfl, he'⟩ := exists_isInvertibleEdge hid hiso e hinv
  exact ⟨e', Subtype.ext he, rfl, he'⟩

/-- The inclusion of `arrowsSubcomplex W` into a larger `arrowsSubcomplex W'` is an isofibration,
if `W` contains the identities and the isomorphisms and is closed under composition. -/
theorem isIsofibration_homOfLE {W' : MorphismProperty FinPointed}
    (hid : ∀ a : FinPointed, W (𝟙 a))
    (hcomp : ∀ {a b c : FinPointed} (f : a ⟶ b) (g : b ⟶ c), W f → W g → W (f ≫ g))
    (hiso : ∀ {a b : FinPointed} (f : a ⟶ b), IsIso f → W f)
    (hle : arrowsSubcomplex.{u} W ≤ arrowsSubcomplex W') :
    IsIsofibration (Subcomplex.homOfLE hle) := by
  refine ⟨fun _ _ i hi => ⟨fun {σ τ} sq => ?_⟩, fun x e he hinv => ?_⟩
  · have sq' : CommSq σ i (arrowsSubcomplex W).ι (τ ≫ (arrowsSubcomplex W').ι) :=
      ⟨by rw [← Category.assoc, ← sq.w, Category.assoc, Subcomplex.homOfLE_ι]⟩
    have := innerFibrations_ι (W := W) hid hcomp i hi
    refine ⟨⟨{ l := sq'.lift, fac_left := sq'.fac_left, fac_right := ?_ }⟩⟩
    rw [← cancel_mono (arrowsSubcomplex W').ι, Category.assoc, Subcomplex.homOfLE_ι]
    exact sq'.fac_right
  · obtain ⟨I⟩ := hinv
    obtain ⟨e', he₁, he'⟩ := exists_isInvertibleEdge hid hiso e.1
      ⟨(I.map (arrowsSubcomplex W').ι).ofEq rfl⟩
    exact ⟨e', Subtype.ext ((congrArg (finPointedNerve.δ 1) he₁).trans (congrArg Subtype.val he)),
      Subtype.ext he₁, he'⟩

/-- `arrowsSubcomplex W` is an ∞-operad over `N(Fin∗)` if `W` contains the identities and the
inert maps, is closed under composition, can be cancelled along the inert maps (`f` inert and
`f ≫ g ∈ W` give `g ∈ W`) and satisfies the Segal condition (a map into `⟨n⟩` is in `W` as soon
as its composites with the maps `ρⁱ : ⟨n⟩ → ⟨1⟩` are). -/
theorem isInfinityOperad_ι (hid : ∀ a : FinPointed, W (𝟙 a))
    (hcomp : ∀ {a b c : FinPointed} (f : a ⟶ b) (g : b ⟶ c), W f → W g → W (f ≫ g))
    (hin : ∀ {a b : FinPointed} (f : a ⟶ b), FinPointed.inert f → W f)
    (hcan : ∀ {a b c : FinPointed} (f : a ⟶ b) (g : b ⟶ c), FinPointed.inert f → W (f ≫ g) → W g)
    (hseg : ∀ {a : FinPointed} {n : ℕ} (f : a ⟶ FinPointed.of n),
      (∀ i, W (f ≫ FinPointed.proj n i)) → W f) :
    IsInfinityOperad (arrowsSubcomplex.{u} W).ι := by
  refine ⟨innerFibrations_ι hid hcomp, fun x g hg hx => ?_,
    fun n x e hx he k => exists_fill hid k (fun _ => hseg) x e hx (fun i => (he i).2.1),
    fun n c hc => ?_⟩
  · exact ⟨⟨g, (mem_one_iff hid g).2 (hin _ hg)⟩, Subtype.ext hx, rfl,
      isCocartesianEdge_ι hid _ (cancel_of_simplex hcan g hg)⟩
  · exact ⟨⟨finStarVertex n, vertex_mem hid _⟩, fun i =>
      ⟨finStarEdge (FinPointed.proj n i), (mem_one_iff hid _).2
        (hin _ (FinPointed.inert_proj n i))⟩, rfl, fun i =>
      ⟨Subtype.ext (ULift.ext _ _ (ComposableArrows.ext₀ rfl)),
        Subtype.ext (Eq.trans (b := finStarVertex 1) (ULift.ext _ _ (ComposableArrows.ext₀ rfl))
          (hc i).symm), rfl,
        isCocartesianEdge_ι hid _ (cancel_of_simplex hcan _ (FinPointed.inert_proj n i))⟩⟩

/-- The trivial ∞-operad `Triv^⊗`: the nerve of the inert maps of `Fin∗` is an ∞-operad. -/
theorem isInfinityOperad_ι_inert : IsInfinityOperad (arrowsSubcomplex.{u} FinPointed.inert).ι :=
  isInfinityOperad_ι FinPointed.inert_id FinPointed.inert_comp (fun _ h => h)
    FinPointed.inert_of_comp FinPointed.inert_of_comp_proj

end arrowsSubcomplex

end SSet
