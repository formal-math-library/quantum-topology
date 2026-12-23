/-
Characters of fundamental groups read on free loops.
-/
import Canon.Lemmas.FundamentalGroup.CircleFreeLoop
import Canon.Lemmas.FundamentalGroup.FreeLoopHomotopy
import Canon.Lemmas.FundamentalGroup.FreeLoopValue
import Canon.Lemmas.FundamentalGroup.KillsLoop
import Canon.Lemmas.FundamentalGroup.Product
import Canon.Lemmas.FundamentalGroup.VanKampen

/-!
# Characters on free loops

A homomorphism from the fundamental group of a path-connected space to a commutative group has a
value on every free loop, so base points play no part in pulling it back.  Characters on two open
sets with path-connected intersection that agree there come from a character on the union, and a
character extends over a disc bundle when it is trivial on the circle of a fibre.

## Main definition

* `FurtherNotions.SpinSurface.IsLoopPullback φ f g`: the character `f` is the pull-back of `g` by `φ`.

## Main results

* `FurtherNotions.SpinSurface.exists_isLoopPullback_union`: gluing.
* `FurtherNotions.SpinSurface.exists_isLoopPullback_filling`: extension over a family of discs.
-/

open Set Topology FundamentalGroup

noncomputable section

namespace FurtherNotions.SpinSurface

variable {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
  {x₀ x₁ : X} {y₀ : Y} {z₀ : Z} {A : Type*} [CommGroup A]

/-- The character `f` of the fundamental group of `X` is the **pull-back** by `φ` of the character
`g` of the fundamental group of `Y`: on every free loop `f` has the value of `g` on the image. -/
def IsLoopPullback (φ : C(X, Y)) (f : FundamentalGroup X x₀ →* A)
    (g : FundamentalGroup Y y₀ →* A) : Prop :=
  ∀ (γ : C(Circle, X)) (a : FundamentalGroup X x₀) (b : FundamentalGroup Y y₀),
    RepresentsLoop a γ → RepresentsLoop b (φ.comp γ) → f a = g b

variable {φ : C(X, Y)} {ψ : C(Y, Z)} {f : FundamentalGroup X x₀ →* A}
  {g : FundamentalGroup Y y₀ →* A} {k : FundamentalGroup Z z₀ →* A}

/-- Characters pull back. -/
theorem exists_isLoopPullback [PathConnectedSpace Y] (φ : C(X, Y)) (g : FundamentalGroup Y y₀ →* A)
    (x₀ : X) : ∃ f : FundamentalGroup X x₀ →* A, IsLoopPullback φ f g := by
  let δ : Path (φ x₀) y₀ := PathConnectedSpace.somePath _ _
  exact ⟨g.comp ((fundamentalGroupMulEquivOfPath δ).toMonoidHom.comp (map φ x₀)),
    fun γ a b ha hb =>
      RepresentsLoop.map_eq g ((representsLoop_mulEquivOfPath_iff δ).2 (ha.map φ)) hb⟩

namespace IsLoopPullback

/-- Pull-backs compose. -/
theorem comp [PathConnectedSpace Y] (h : IsLoopPullback φ f g) (h' : IsLoopPullback ψ g k) :
    IsLoopPullback (ψ.comp φ) f k := fun γ a c ha hc => by
  obtain ⟨b, hb⟩ := exists_representsLoop y₀ (φ.comp γ)
  exact (h γ a b ha hb).trans (h' _ b c hb hc)

/-- A pull-back by a composite is a pull-back in two steps. -/
theorem of_comp [PathConnectedSpace Z] (h : IsLoopPullback (ψ.comp φ) f k)
    (h' : IsLoopPullback ψ g k) : IsLoopPullback φ f g := fun γ a b ha hb => by
  obtain ⟨c, hc⟩ := exists_representsLoop z₀ (ψ.comp (φ.comp γ))
  exact (h γ a c ha hc).trans (h' _ b c hb hc).symm

/-- The pull-back by a homeomorphism can be undone. -/
theorem homeomorph_symm (e : X ≃ₜ Y) (h : IsLoopPullback (e : C(X, Y)) f g) :
    IsLoopPullback (e.symm : C(Y, X)) g f := fun γ b a hb ha => by
  refine (h _ a b ha ?_).symm
  rwa [show (e : C(X, Y)).comp ((e.symm : C(Y, X)).comp γ) = γ from
    ContinuousMap.ext fun z => e.apply_symm_apply _]

/-- The value of a character on based loops pulls back. -/
theorem of_comp_map {φ : C(X, Y)} {g : FundamentalGroup Y (φ x₀) →* A}
    (h : g.comp (map φ x₀) = f) : IsLoopPullback φ f g := fun γ a b ha hb => by
  rw [← h]
  exact RepresentsLoop.map_eq g (ha.map φ) hb

end IsLoopPullback

/-- **Gluing of characters.**  A space is covered by the images of two open embeddings of
path-connected spaces, and the images meet in the image of a path-connected space.  Two characters
that restrict to one character of the intersection are the restrictions of a character. -/
theorem exists_isLoopPullback_union {P Q N : Type*} [TopologicalSpace P] [TopologicalSpace Q]
    [TopologicalSpace N] [PathConnectedSpace P] [PathConnectedSpace Q] [PathConnectedSpace N]
    [PathConnectedSpace X] {i : C(P, X)} {j : C(Q, X)} {k : C(N, P)} {l : C(N, Q)}
    (hi : IsOpenEmbedding i) (hj : IsOpenEmbedding j) (hk : IsEmbedding (i.comp k))
    (hkl : i.comp k = j.comp l) (hU : range i ∪ range j = univ)
    (hN : range i ∩ range j ⊆ range (i.comp k)) {p₀ : P} {q₀ : Q} {n₀ : N}
    {f : FundamentalGroup P p₀ →* A} {g : FundamentalGroup Q q₀ →* A}
    {u : FundamentalGroup N n₀ →* A} (hf : IsLoopPullback k u f) (hg : IsLoopPullback l u g)
    (x₀ : X) : ∃ h : FundamentalGroup X x₀ →* A, IsLoopPullback i f h ∧ IsLoopPullback j g h := by
  have hkl' : ∀ n, i (k n) = j (l n) := DFunLike.congr_fun hkl
  have hxi : i (k n₀) ∈ range i := ⟨_, rfl⟩
  have hxj : i (k n₀) ∈ range j := ⟨_, (hkl' n₀).symm⟩
  let eP : P ≃ₜ range i := hi.isEmbedding.toHomeomorph
  let eQ : Q ≃ₜ range j := hj.isEmbedding.toHomeomorph
  let eN : N ≃ₜ range (i.comp k) := hk.toHomeomorph
  obtain ⟨f', hf'⟩ := exists_isLoopPullback (eP.symm : C(range i, P)) f ⟨_, hxi⟩
  obtain ⟨g', hg'⟩ := exists_isLoopPullback (eQ.symm : C(range j, Q)) g ⟨_, hxj⟩
  have hPs : ∀ y : range i, i (eP.symm y) = y := fun y =>
    congrArg Subtype.val (eP.apply_symm_apply y)
  have hQs : ∀ y : range j, j (eQ.symm y) = y := fun y =>
    congrArg Subtype.val (eQ.apply_symm_apply y)
  have hNs : ∀ y : range (i.comp k), i (k (eN.symm y)) = y := fun y =>
    congrArg Subtype.val (eN.apply_symm_apply y)
  have hpc : IsPathConnected (range i ∩ range j) := by
    have h : range i ∩ range j = range (i.comp k) := Subset.antisymm hN (by
      rintro _ ⟨n, rfl⟩
      exact ⟨⟨_, rfl⟩, ⟨_, (hkl' n).symm⟩⟩)
    rw [h]
    exact isPathConnected_range (i.comp k).continuous
  obtain ⟨h₁, ⟨hhf, hhg⟩, -⟩ := existsUnique_monoidHom_of_isOpen_union hi.isOpen_range
    hj.isOpen_range hU (isPathConnected_range i.continuous) (isPathConnected_range j.continuous)
    hpc hxi hxj f' g' fun c => by
      obtain ⟨γ, hγ⟩ := exists_representsLoop_self c
      let δ : C(Circle, N) := (eN.symm : C(range (i.comp k), N)).comp
        ((ContinuousMap.inclusion hN).comp γ)
      obtain ⟨n, hn⟩ := exists_representsLoop n₀ δ
      obtain ⟨a, ha⟩ := exists_representsLoop p₀ (k.comp δ)
      obtain ⟨b, hb⟩ := exists_representsLoop q₀ (l.comp δ)
      have h1 : (eP.symm : C(range i, P)).comp ((ContinuousMap.inclusion inter_subset_left).comp γ)
          = k.comp δ := ContinuousMap.ext fun z => hi.injective
        ((hPs _).trans (hNs ⟨_, hN (γ z).2⟩).symm)
      have h2 : (eQ.symm : C(range j, Q)).comp ((ContinuousMap.inclusion inter_subset_right).comp γ)
          = l.comp δ := ContinuousMap.ext fun z => hj.injective
        ((hQs _).trans ((hNs ⟨_, hN (γ z).2⟩).symm.trans (hkl' _)))
      exact ((hf' _ _ a (hγ.map _) (h1 ▸ ha)).trans (hf δ n a hn ha).symm).trans
        ((hg δ n b hn hb).trans (hg' _ _ b (hγ.map _) (h2 ▸ hb)).symm)
  have := isPathConnected_iff_pathConnectedSpace.1 (isPathConnected_range i.continuous)
  have := isPathConnected_iff_pathConnectedSpace.1 (isPathConnected_range j.continuous)
  have hi₀ : IsLoopPullback (⟨Subtype.val, continuous_subtype_val⟩ : C(range i, X)) f' h₁ :=
    IsLoopPullback.of_comp_map hhf
  have hj₀ : IsLoopPullback (⟨Subtype.val, continuous_subtype_val⟩ : C(range j, X)) g' h₁ :=
    IsLoopPullback.of_comp_map hhg
  have hi₁ : IsLoopPullback i f h₁ := (hf'.homeomorph_symm eP.symm).comp hi₀
  have hj₁ : IsLoopPullback j g h₁ := (hg'.homeomorph_symm eQ.symm).comp hj₀
  obtain ⟨h, hh⟩ := exists_isLoopPullback (ContinuousMap.id X) h₁ x₀
  have hs : IsLoopPullback (ContinuousMap.id X) h₁ h := hh.homeomorph_symm (Homeomorph.refl X)
  exact ⟨h, hi₁.comp hs, hj₁.comp hs⟩

/-- The value of a character on a loop of a product is the product of the values on the slices. -/
theorem apply_eq_slice_mul_slice {x : X} {y : Y} (f : FundamentalGroup (X × Y) (x, y) →* A)
    (a : FundamentalGroup (X × Y) (x, y)) :
    f a = f.comp (map (sliceLeft y) x) (map ContinuousMap.fst (x, y) a) *
      f.comp (map (sliceRight x) y) (map ContinuousMap.snd (x, y) a) := by
  let b : FundamentalGroup (X × Y) (x, y) := map (sliceLeft y) x (map ContinuousMap.fst (x, y) a)
  let c : FundamentalGroup (X × Y) (x, y) := map (sliceRight x) y (map ContinuousMap.snd (x, y) a)
  have h : a = b * c := (prodMulEquiv x y).injective (by
    rw [map_mul]
    refine Eq.trans ?_ (congrArg₂ (· * ·) (prodMulEquiv_map_inl x y _)
      (prodMulEquiv_map_inr x y _)).symm
    exact Prod.ext (mul_one _).symm (one_mul _).symm)
  exact (congrArg f h).trans (map_mul f b c)

/-- A character of a product with the circle that is trivial on one circle does not change when
the circle coordinate is forgotten. -/
theorem isLoopPullback_slice [PathConnectedSpace Y] {p₀ : Circle × Y}
    {f : FundamentalGroup (Circle × Y) p₀ →* A} {y₁ : Y}
    (hf : KillsLoop f (⟨fun u => (u, y₁), by fun_prop⟩ : C(Circle, Circle × Y))) :
    IsLoopPullback (⟨fun p => (1, p.2), by fun_prop⟩ : C(Circle × Y, Circle × Y)) f f := by
  obtain ⟨x, y⟩ := p₀
  intro γ a b ha hb
  -- the character is trivial on the circles
  let c₀ : FundamentalGroup Circle x := (Circle.fundamentalGroupEquiv x).symm
    (Multiplicative.ofAdd 1)
  have hc₀ : RepresentsLoop c₀ (ContinuousMap.id Circle) := by
    rw [Circle.representsLoop_iff, Circle.degree_id, MulEquiv.apply_symm_apply]
  let F : FundamentalGroup Circle x →* A := f.comp (map (sliceLeft y) x)
  have h₀ : F c₀ = 1 := hf _ ((hc₀.map (sliceLeft y)).of_homotopic (by
    let δ : Path y y₁ := PathConnectedSpace.somePath _ _
    exact ⟨⟨⟨fun p => (p.2, δ p.1), by fun_prop⟩, fun u => Prod.ext rfl δ.source,
      fun u => Prod.ext rfl δ.target⟩⟩))
  have h₁ : ∀ c, F c = 1 := fun c => by
    have hc : c = c₀ ^ Multiplicative.toAdd (Circle.fundamentalGroupEquiv x c) := by
      refine (Circle.fundamentalGroupEquiv x).injective ?_
      rw [map_zpow, MulEquiv.apply_symm_apply, ← ofAdd_zsmul, smul_eq_mul, mul_one, ofAdd_toAdd]
    rw [hc, map_zpow, h₀, one_zpow]
  refine ((apply_eq_slice_mul_slice f a).trans (congrArg (· * _) (h₁ _))).trans
    ((one_mul _).trans ?_)
  refine RepresentsLoop.map_eq f (((ha.map ContinuousMap.snd).map (sliceRight x)).of_homotopic ?_)
    hb
  let δ : Path x 1 := PathConnectedSpace.somePath _ _
  exact ⟨⟨⟨fun p => (δ p.1, (γ p.2).2), by fun_prop⟩, fun u => Prod.ext δ.source rfl,
    fun u => Prod.ext δ.target rfl⟩⟩

/-- **Filling.**  A space `N` with coordinates in the product of the circle and `Y`, up to homotopy,
lies in a space `B` that is carried back to the slice of `N` over a point of the circle.  A
character of `N` that is trivial on one circle extends to `B`. -/
theorem exists_isLoopPullback_filling {N B : Type*} [TopologicalSpace N] [TopologicalSpace B]
    [PathConnectedSpace N] [PathConnectedSpace Y] {ι : C(N, B)} {κ : C(B, N)} {e : C(Circle × Y, N)}
    {d : C(N, Circle × Y)} (hed : (e.comp d).Homotopic (ContinuousMap.id N))
    (hκ : ∀ x, κ (ι x) = e (1, (d x).2)) {n₀ : N} {f : FundamentalGroup N n₀ →* A} {y₁ : Y}
    (hf : KillsLoop f (e.comp (⟨fun u => (u, y₁), by fun_prop⟩ : C(Circle, Circle × Y))))
    (b₀ : B) : ∃ g : FundamentalGroup B b₀ →* A, IsLoopPullback ι f g := by
  obtain ⟨g, hg⟩ := exists_isLoopPullback κ f b₀
  obtain ⟨f₁, hf₁⟩ := exists_isLoopPullback e f (d n₀)
  have : PathConnectedSpace (Circle × Y) := inferInstance
  have hs : IsLoopPullback (⟨fun p => (1, p.2), by fun_prop⟩ : C(Circle × Y, Circle × Y)) f₁ f₁ :=
    isLoopPullback_slice fun a ha => by
      obtain ⟨b, hb⟩ := exists_representsLoop n₀ (e.comp (⟨fun u => (u, y₁), by fun_prop⟩ :
        C(Circle, Circle × Y)))
      rw [hf₁ _ a b ha hb, hf b hb]
  refine ⟨g, fun γ a b ha hb => ?_⟩
  obtain ⟨a', ha'⟩ := exists_representsLoop n₀ (κ.comp (ι.comp γ))
  obtain ⟨c, hc⟩ := exists_representsLoop (d n₀) (d.comp γ)
  obtain ⟨c', hc'⟩ := exists_representsLoop (d n₀)
    ((⟨fun p => (1, p.2), by fun_prop⟩ : C(Circle × Y, Circle × Y)).comp (d.comp γ))
  have h1 : f a = f₁ c := (hf₁ _ c a hc (ha.of_homotopic
    (ContinuousMap.Homotopic.comp hed.symm (ContinuousMap.Homotopic.refl γ)))).symm
  have h2 : f₁ c' = f a' := hf₁ _ c' a' hc' (by
    rwa [show κ.comp (ι.comp γ) = e.comp ((⟨fun p => (1, p.2), by fun_prop⟩ :
      C(Circle × Y, Circle × Y)).comp (d.comp γ)) from ContinuousMap.ext fun z => hκ _] at ha')
  rw [h1, hs _ c c' hc hc', h2, hg _ b a' hb ha']

end FurtherNotions.SpinSurface

end
