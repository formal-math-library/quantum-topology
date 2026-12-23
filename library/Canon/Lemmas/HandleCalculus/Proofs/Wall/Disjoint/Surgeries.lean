/-
Surgery on several good tubes at once in a pair of exchanges.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Wall.ExchangeComm
import Canon.Lemmas.HandleCalculus.Proofs.Wall.Frames.GoodSurgery

/-!
# Surgery on good tubes off two spheres

Let two sphere tubes of a simply connected manifold be exchanged with two simply connected
manifolds of even form.  Surgery on disjoint circle tubes off both, which are good in both
manifolds, stabilises both of them once for each tube and leaves the spheres exchanged with the
results.

## Main definitions

* `HandleCalculus.Wall.IsMultiExchange`: an exchange along several tubes.

## Main results

* `HandleCalculus.Wall.exists_surgeries`: the stabilisations and the exchanges.
-/

open Set Function Filter Topology Metric
open BordismB (IsStabilisation)
open Manifold.CircleSurgery (circleVector)
open scoped Manifold ContDiff

noncomputable section

namespace HandleCalculus.Wall

variable {n : ℕ} {Z Z' M M₁ : ClosedFour}

/-- The map `K` exchanges the circle tubes `U` in `M` with the sphere tubes `G` in `M₁`: off the
cores it is a positive diffeomorphism which swaps the meridians of each pair. -/
structure IsMultiExchange (M M₁ : ClosedFour) (U : Fin n → CircleModel → M.carrier)
    (G : Fin n → SphereModel → M₁.carrier) (K : M.carrier → M₁.carrier) : Prop where
  sphereTube : ∀ j, IsSphereTube M₁ (G j)
  disjoint_cores : Pairwise fun i j => Disjoint (sphereCore (G i)) (sphereCore (G j))
  isLocalDiffeomorphAt : ∀ x ∉ ⋃ j, circleCore (U j),
    IsLocalDiffeomorphAt (𝓡∂ 4) (𝓡∂ 4) ∞ K x
  preservesAt : ∀ x ∉ ⋃ j, circleCore (U j), M.orientation.PreservesAt M₁.orientation K x
  injOn : InjOn K (⋃ j, circleCore (U j))ᶜ
  image_eq : K '' (⋃ j, circleCore (U j))ᶜ = (⋃ j, sphereCore (G j))ᶜ
  map_tube : ∀ j, ∀ a : EuclideanSpace ℝ (Fin 3), a ≠ 0 → ∀ θ : Circle,
    K (U j (a, θ)) = G j (Schoenflies.sphereRetraction 2 a, ‖a‖ • circleVector θ)

/-- A point off all the cores goes off all the cores. -/
theorem IsMultiExchange.apply_notMem {U : Fin n → CircleModel → M.carrier}
    {G : Fin n → SphereModel → M₁.carrier} {K : M.carrier → M₁.carrier}
    (h : IsMultiExchange M M₁ U G K) {x : M.carrier} (hx : x ∉ ⋃ j, circleCore (U j)) (j : Fin n) :
    K x ∉ sphereCore (G j) := fun hc =>
  h.image_eq.subset ⟨x, hx, rfl⟩ (mem_iUnion.2 ⟨j, hc⟩)

/-- Three thinnings of a tube. -/
def thinThrice {X : Type*} (r : ℝ × ℝ × ℝ) (T : CircleModel → X) : CircleModel → X :=
  thinCircle r.2.2 (thinCircle r.2.1 (thinCircle r.1 T))

/-- The tube is good in the manifold exchanged with the sphere. -/
def IsGoodOver (T : CircleModel → Z.carrier) (h : Z.carrier → M.carrier)
    (U : CircleModel → M.carrier) : Prop :=
  ∃ (V : CircleModel → Z.carrier) (hV : IsCircleTube Z V),
    Disjoint (range T) (range V) ∧ h ∘ V = U ∧ hV.IsGood

/-- Thinning keeps the range within that of the tube. -/
theorem range_thinCircle_subset {X : Type*} (r : ℝ) (T : CircleModel → X) :
    range (thinCircle r T) ⊆ range T :=
  range_subset_iff.2 fun _ => mem_range_self _

/-- Three thinnings keep the range within that of the tube. -/
theorem range_thinThrice_subset {X : Type*} (r : ℝ × ℝ × ℝ) (T : CircleModel → X) :
    range (thinThrice r T) ⊆ range T :=
  (range_thinCircle_subset _ _).trans ((range_thinCircle_subset _ _).trans
    (range_thinCircle_subset _ _))

/-- A tube still good after surgery on another one. -/
private theorem IsGoodOver.surgery {Z₁ : ClosedFour} [SimplyConnectedSpace Z.carrier]
    {T V₀ : CircleModel → Z.carrier} {h : Z.carrier → M.carrier} {U : CircleModel → M.carrier}
    {U₀ : CircleModel → M.carrier} {G : SphereModel → Z₁.carrier} {k : Z.carrier → Z₁.carrier}
    {k₂ : M.carrier → M₁.carrier} {h₁ : Z₁.carrier → M₁.carrier}
    (hg : IsGoodOver T h U) (e : IsExchange Z Z₁ V₀ G k) (hsp : IsSpinOn Z₁.orientation univ)
    (hT : Disjoint (range T) (range V₀)) (hVU : h ∘ V₀ = U₀)
    (hU : Disjoint (range U₀) (range U))
    (hh : ∀ z, z ∉ circleCore T → z ∉ circleCore V₀ → h₁ (k z) = k₂ (h z)) :
    IsGoodOver (k ∘ T) h₁ (k₂ ∘ U) := by
  obtain ⟨V, hV, hd, rfl, hgood⟩ := hg
  have hV₀ : ∀ p, V p ∉ circleCore V₀ := by
    rintro p ⟨q, -, hq⟩
    refine disjoint_left.1 hU ⟨q, ?_⟩ (mem_range_self p)
    rw [← hVU]
    exact congrArg h hq
  have hVT : ∀ p, V p ∉ circleCore T := fun p hp =>
    disjoint_left.1 hd (image_subset_range _ _ hp) (mem_range_self p)
  have hTV : ∀ p, T p ∉ circleCore V₀ := fun p hp =>
    disjoint_left.1 hT (mem_range_self p) (image_subset_range _ _ hp)
  have hkV : IsCircleTube Z₁ (k ∘ V) := hV.comp (fun p => e.isLocalDiffeomorphAt _ (hV₀ p))
    (fun p => e.preservesAt _ (hV₀ p)) (e.injOn.mono (range_subset_iff.2 hV₀))
  refine ⟨k ∘ V, hkV, disjoint_left.2 ?_, funext fun p => hh _ (hVT p) (hV₀ p),
    hgood.surgery e hsp hV₀ hkV⟩
  rintro _ ⟨p, rfl⟩ ⟨q, hq⟩
  exact disjoint_left.1 hd (mem_range_self p) ⟨q, e.injOn (hV₀ q) (hTV p) hq⟩

/-- One surgery on each side over a common one. -/
private theorem exists_surgery_step [SimplyConnectedSpace Z.carrier]
    [SimplyConnectedSpace Z'.carrier] [SimplyConnectedSpace M.carrier] (hev : HasEvenForm Z)
    (hev' : HasEvenForm Z') {T : CircleModel → Z.carrier} {T' : CircleModel → Z'.carrier}
    {h : Z.carrier → M.carrier} {h' : Z'.carrier → M.carrier} {U : CircleModel → M.carrier}
    (hU : IsCircleTube M U) (hg : IsGoodOver T h U) (hg' : IsGoodOver T' h' U) :
    ∃ (r : ℝ × ℝ × ℝ) (Z₁ Z₁' M₁ : ClosedFour) (V : CircleModel → Z.carrier)
      (V' : CircleModel → Z'.carrier) (H : SphereModel → Z₁.carrier)
      (H' : SphereModel → Z₁'.carrier) (G : SphereModel → M₁.carrier) (k₁ : Z.carrier → Z₁.carrier)
      (k₁' : Z'.carrier → Z₁'.carrier) (k : M.carrier → M₁.carrier),
      0 < r.1 ∧ 0 < r.2.1 ∧ 0 < r.2.2 ∧ SimplyConnectedSpace M₁.carrier ∧
      BordismB.IsSphereProductSum Z Z₁ ∧ BordismB.IsSphereProductSum Z' Z₁' ∧
      Disjoint (range T) (range V) ∧ Disjoint (range T') (range V') ∧
      h ∘ V = thinThrice r U ∧ h' ∘ V' = thinThrice r U ∧ IsExchange Z Z₁ V H k₁ ∧
      IsExchange Z' Z₁' V' H' k₁' ∧ IsExchange M M₁ (thinThrice r U) G k := by
  obtain ⟨V, hV, hd, rfl, hgood⟩ := hg
  obtain ⟨V', hV', hd', hVU', hgood'⟩ := hg'
  obtain ⟨a, M₁, G, k, ha, hM₁, ek⟩ := hU.exists_exchange
  obtain ⟨b, Z₁, H, k₁, hb, hZ₁, e₁⟩ := (hgood.thin ha).exists_exchange hev
  obtain ⟨c, Z₁', H', k₁', hc, hZ₁', e₁'⟩ := ((hgood'.thin ha).thin hb).exists_exchange hev'
  refine ⟨(a, b, c), Z₁, Z₁', M₁, thinThrice (a, b, c) V, thinThrice (a, b, c) V', thinSphere c H,
    H', thinSphere c (thinSphere b G), k₁, k₁', k, ha, hb, hc, hM₁, hZ₁, hZ₁',
    hd.mono_right (range_thinThrice_subset _ _), hd'.mono_right (range_thinThrice_subset _ _),
    rfl, ?_, e₁.thin hc, e₁', (ek.thin hb).thin hc⟩
  rw [← hVU']
  rfl

/-- **Surgery on good tubes**: disjoint tubes off two spheres which are good on both sides give
stabilisations of both manifolds, exchanged with the spheres carried into one manifold. -/
theorem exists_surgeries :
    ∀ {n : ℕ} {Z Z' M : ClosedFour} [SimplyConnectedSpace Z.carrier]
      [SimplyConnectedSpace Z'.carrier] [SimplyConnectedSpace M.carrier],
      HasEvenForm Z → HasEvenForm Z' →
      ∀ {T : CircleModel → Z.carrier} {T' : CircleModel → Z'.carrier}
        {F F' : SphereModel → M.carrier} {h : Z.carrier → M.carrier} {h' : Z'.carrier → M.carrier},
        IsExchange Z M T F h → IsExchange Z' M T' F' h' →
        ∀ U : Fin n → CircleModel → M.carrier, (∀ j, IsCircleTube M (U j)) →
          (Pairwise fun i j => Disjoint (range (U i)) (range (U j))) →
          (∀ j, IsGoodOver T h (U j)) → (∀ j, IsGoodOver T' h' (U j)) →
          ∃ (Z₁ Z₁' M₁ : ClosedFour) (r : Fin n → ℝ × ℝ × ℝ)
            (G : Fin n → SphereModel → M₁.carrier) (K : M.carrier → M₁.carrier)
            (T₁ : CircleModel → Z₁.carrier) (T₁' : CircleModel → Z₁'.carrier)
            (h₁ : Z₁.carrier → M₁.carrier) (h₁' : Z₁'.carrier → M₁.carrier),
            IsStabilisation n Z Z₁ ∧ IsStabilisation n Z' Z₁' ∧
            (∀ j, 0 < (r j).1 ∧ 0 < (r j).2.1 ∧ 0 < (r j).2.2) ∧
            IsMultiExchange M M₁ (fun j => thinThrice (r j) (U j)) G K ∧
            IsExchange Z₁ M₁ T₁ (K ∘ F) h₁ ∧ IsExchange Z₁' M₁ T₁' (K ∘ F') h₁' := by
  intro n
  induction n with
  | zero =>
    intro Z Z' M _ _ _ _ _ T T' F F' h h' e e' U _ _ _ _
    refine ⟨Z, Z', M, fun j => j.elim0, fun j => j.elim0, id, T, T', h, h',
      BordismB.Equiv.refl Z, BordismB.Equiv.refl Z', fun j => j.elim0,
      ⟨fun j => j.elim0, fun j => j.elim0,
        fun x _ => (Diffeomorph.refl (𝓡∂ 4) M.carrier ∞).isLocalDiffeomorph x,
        fun x _ => M.orientation.preservesAt_id x, injOn_id _, ?_, fun j => j.elim0⟩, e, e'⟩
    simp
  | succ n ih =>
    intro Z Z' M _ _ _ hev hev' T T' F F' h h' e e' U hU hdis hg hg'
    obtain ⟨r₀, Z₁, Z₁', M₁, V, V', H, H', G₀, k₁, k₁', k, hr₁, hr₂, hr₃, hM₁, hs, hs', hTV, hTV',
      hVU, hVU', e₁, e₁', ek⟩ := exists_surgery_step hev hev' (hU 0) (hg 0) (hg' 0)
    obtain ⟨h₁, eh, -, hh⟩ := e.exists_comm e₁ (hVU.symm ▸ ek) hTV
    obtain ⟨h₁', eh', -, hh'⟩ := e'.exists_comm e₁' (hVU'.symm ▸ ek) hTV'
    have := simplyConnectedSpace_sphereProductSum hs
    have := simplyConnectedSpace_sphereProductSum hs'
    have hev₁ := hev.sphereProductSum hs
    have hev₁' := hev'.sphereProductSum hs'
    have h0 : ∀ l : Fin n, Disjoint (range (thinThrice r₀ (U 0))) (range (U l.succ)) := fun l =>
      (hdis (Fin.succ_ne_zero l).symm).mono_left (range_thinThrice_subset _ _)
    have hoff : ∀ (l : Fin n) p, U l.succ p ∉ circleCore (thinThrice r₀ (U 0)) := fun l p hp =>
      disjoint_left.1 (h0 l) (image_subset_range _ _ hp) (mem_range_self p)
    obtain ⟨Z₂, Z₂', M₂, r, G, K, T₂, T₂', h₂, h₂', hst, hst', hr, hK, e₂, e₂'⟩ :=
      ih hev₁ hev₁' eh eh' (fun l => k ∘ U l.succ)
        (fun l => (hU l.succ).comp (fun p => ek.isLocalDiffeomorphAt _ (hoff l p))
          (fun p => ek.preservesAt _ (hoff l p))
          (ek.injOn.mono (range_subset_iff.2 fun p => hoff l p)))
        (fun i j hij => disjoint_left.2 (by
          rintro _ ⟨p, rfl⟩ ⟨q, hq⟩
          exact disjoint_left.1 (hdis fun he => hij (Fin.succ_injective _ he)) (mem_range_self p)
            ⟨q, ek.injOn (hoff j q) (hoff i p) hq⟩))
        (fun l => (hg l.succ).surgery e₁ (isSpinOn_univ_of_hasEvenForm hev₁) hTV hVU (h0 l) hh)
        fun l => (hg' l.succ).surgery e₁' (isSpinOn_univ_of_hasEvenForm hev₁') hTV' hVU' (h0 l) hh'
    set U₁ : Fin n → CircleModel → M₁.carrier := fun l => thinThrice (r l) (k ∘ U l.succ)
    have hU₁ : ∀ l, U₁ l = k ∘ thinThrice (r l) (U l.succ) := fun l => rfl
    have hoff' : ∀ (l : Fin n) p, thinThrice (r l) (U l.succ) p ∉
        circleCore (thinThrice r₀ (U 0)) := fun l p hp =>
      disjoint_left.1 (h0 l) (image_subset_range _ _ hp)
        (range_thinThrice_subset _ _ (mem_range_self p))
    -- the new core and the new sphere avoid the later tubes
    have hG₀ : ∀ q, G₀ q ∉ ⋃ l, circleCore (U₁ l) := by
      rintro q hq
      obtain ⟨l, p, -, hp⟩ := mem_iUnion.1 hq
      exact ek.disjoint_range_image ((h0 l).mono_right (range_thinThrice_subset (r l) _)) p
        ⟨q, hp.symm⟩
    have hkx : ∀ x, x ∉ circleCore (thinThrice r₀ (U 0)) →
        x ∉ ⋃ l : Fin n, circleCore (thinThrice (r l) (U l.succ)) →
        k x ∉ ⋃ l, circleCore (U₁ l) := fun x hx0 hx hkm => by
      obtain ⟨l, p, hp0, hp⟩ := mem_iUnion.1 hkm
      rw [hU₁] at hp
      exact hx (mem_iUnion.2 ⟨l, p, hp0, ek.injOn (hoff' l p) hx0 hp⟩)
    refine ⟨Z₂, Z₂', M₂, Fin.cons r₀ r, Fin.cons (K ∘ G₀) G, K ∘ k, T₂, T₂', h₂, h₂',
      Nat.add_comm 1 n ▸ stabilisation_add (m := 1) ⟨Z, BordismB.Equiv.refl Z, hs⟩ hst,
      Nat.add_comm 1 n ▸ stabilisation_add (m := 1) ⟨Z', BordismB.Equiv.refl Z', hs'⟩ hst',
      Fin.cases ⟨hr₁, hr₂, hr₃⟩ hr, ?_, e₂, e₂'⟩
    let U' : Fin (n + 1) → CircleModel → M.carrier :=
      fun j => thinThrice ((Fin.cons r₀ r : Fin (n + 1) → ℝ × ℝ × ℝ) j) (U j)
    have hU0 : U' 0 = thinThrice r₀ (U 0) := rfl
    have hUs : ∀ l : Fin n, U' l.succ = thinThrice (r l) (U l.succ) := fun l => rfl
    have hsplit : ∀ x, x ∉ ⋃ j, circleCore (U' j) → x ∉ circleCore (thinThrice r₀ (U 0)) ∧
        k x ∉ ⋃ l, circleCore (U₁ l) := fun x hx =>
      have h0x : x ∉ circleCore (thinThrice r₀ (U 0)) := fun h =>
        hx (mem_iUnion.2 ⟨0, h⟩)
      ⟨h0x, hkx x h0x fun h => by
        obtain ⟨l, hl⟩ := mem_iUnion.1 h
        exact hx (mem_iUnion.2 ⟨l.succ, hl⟩)⟩
    have hsph : IsSphereTube M₂ (K ∘ G₀) := ek.sphereTube.comp
      (fun q => hK.isLocalDiffeomorphAt _ (hG₀ q)) (fun q => hK.preservesAt _ (hG₀ q))
      (hK.injOn.mono (range_subset_iff.2 hG₀))
    have hcore : ∀ y ∈ sphereCore (W := M₂) (K ∘ G₀), ∀ l, y ∉ sphereCore (G l) := by
      rintro _ ⟨q, -, rfl⟩ l
      exact hK.apply_notMem (hG₀ q) l
    refine ⟨Fin.cases hsph hK.sphereTube, ?_, fun x hx => ?_, fun x hx => ?_, ?_, ?_, ?_⟩
    · intro i j hij
      refine disjoint_left.2 ?_
      induction i using Fin.cases with
      | zero =>
        induction j using Fin.cases with
        | zero => exact absurd rfl hij
        | succ j => exact fun y hy => hcore y hy j
      | succ i =>
        induction j using Fin.cases with
        | zero => exact fun y hy hy' => hcore y hy' i hy
        | succ j =>
          simp only [Fin.cons_succ]
          exact disjoint_left.1 (hK.disjoint_cores fun he => hij (congrArg Fin.succ he))
    · exact IsLocalDiffeomorphAt.comp _ _ (ek.isLocalDiffeomorphAt x (hsplit x hx).1)
        (hK.isLocalDiffeomorphAt _ (hsplit x hx).2)
    · exact Manifold.Orientation.PreservesAt.comp (hK.preservesAt _ (hsplit x hx).2)
        (ek.preservesAt x (hsplit x hx).1)
        ((hK.isLocalDiffeomorphAt _ (hsplit x hx).2).contMDiffAt.mdifferentiableAt (by simp))
        ((ek.isLocalDiffeomorphAt x (hsplit x hx).1).contMDiffAt.mdifferentiableAt (by simp))
    · intro x hx y hy hxy
      exact ek.injOn (hsplit x hx).1 (hsplit y hy).1
        (hK.injOn (hsplit x hx).2 (hsplit y hy).2 hxy)
    · ext y
      constructor
      · rintro ⟨x, hx, rfl⟩ hy
        obtain ⟨j, hj⟩ := mem_iUnion.1 hy
        induction j using Fin.cases with
        | zero =>
          obtain ⟨q, hq, hqx⟩ := hj
          exact ek.apply_notMem (hsplit x hx).1
            ⟨q, hq, hK.injOn (hG₀ q) (hsplit x hx).2 hqx⟩
        | succ l => exact hK.apply_notMem (hsplit x hx).2 l hj
      · intro hy
        obtain ⟨w, hw, rfl⟩ := hK.image_eq.symm.subset
          (show y ∈ (⋃ l, sphereCore (G l))ᶜ from fun h => by
            obtain ⟨l, hl⟩ := mem_iUnion.1 h
            exact hy (mem_iUnion.2 ⟨l.succ, hl⟩))
        have hw0 : w ∉ sphereCore G₀ := fun ⟨q, hq, hqw⟩ =>
          hy (mem_iUnion.2 ⟨0, q, hq, congrArg K hqw⟩)
        obtain ⟨x, hx, rfl⟩ := ek.exists_apply_eq hw0
        refine ⟨x, fun hxm => ?_, rfl⟩
        obtain ⟨j, hj⟩ := mem_iUnion.1 hxm
        induction j using Fin.cases with
        | zero => exact hx hj
        | succ l =>
          obtain ⟨p, hp, rfl⟩ := hj
          exact hw (mem_iUnion.2 ⟨l, p, hp, rfl⟩)
    · intro j a ha θ
      induction j using Fin.cases with
      | zero => exact congrArg K (ek.map_tube a ha θ)
      | succ l => exact hK.map_tube l a ha θ

end HandleCalculus.Wall

end
