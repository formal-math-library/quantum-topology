/-
The homotopy quotient of an orbibundle with a linear action of the multiplicative group.
-/
import Canon.Lemmas.GromovWitten.Orbibundle.Parameter
import Canon.Lemmas.GromovWitten.Orbibundle.Product
import Canon.Lemmas.GromovWitten.Orbibundle.Slice
import Canon.Lemmas.OpenCochains.Thom.OrbiAtlas

/-!
# Linear actions on orbibundles

The multiplicative group acts on the total space of an orbibundle by linear maps of the fibres.
Then the homotopy quotient is an orbibundle over that of the base with the trivial action.  Its
charts are the products of the charts of the orbibundle with the slices.

## Main definitions

* `OpenCochains.OrbiAtlas.IsLinearAction`: the scalars act by linear maps of the fibres.
* `OpenCochains.OrbiAtlas.IsLinearAction.quotientAtlas`: the atlas of the homotopy quotient.
-/

open Set Topology AlgebraicTopology StableMappingClass.Recon GromovWitten

noncomputable section

namespace OpenCochains.OrbiAtlas

attribute [local instance] nonzeroSeqAction

variable {B W : Type} [TopologicalSpace B] [TopologicalSpace W] [MulAction (Unit → ℂˣ) W]
  [ContinuousSMul (Unit → ℂˣ) W] {q : C(W, B)} {D : Set W} {m : ℕ}

/-- The scalars act on an orbibundle by **linear maps of the fibres**. -/
def IsLinearAction (A : OrbiAtlas q D m) : Prop :=
  ∀ i, ∀ x ∈ (A.chart i).source, ∀ t : Unit → ℂˣ, ∃ L : (Fin (m + 1) → ℂ) ≃L[ℂ] (Fin (m + 1) → ℂ),
    ∀ v, t • (A.chart i).toTotal (x, v) = (A.chart i).toTotal (x, L v)

variable {A : OrbiAtlas q D m} (h : A.IsLinearAction)

omit [MulAction (Unit → ℂˣ) W] [ContinuousSMul (Unit → ℂˣ) W] in
/-- Every vector lies in a chart. -/
theorem exists_toTotal_eq (A : OrbiAtlas q D m) (w : W) :
    ∃ i, ∃ x ∈ (A.chart i).source, ∃ v, (A.chart i).toTotal (x, v) = w := by
  obtain ⟨i, x, hx, hxw⟩ := A.cover (q w)
  exact ⟨i, x, hx, (A.chart i).exists_toTotal x hx w hxw.symm⟩

omit [ContinuousSMul (Unit → ℂˣ) W] in
include h in
/-- The scalars act over the base. -/
theorem IsLinearAction.proj_smul (t : Unit → ℂˣ) (w : W) : q (t • w) = q w := by
  obtain ⟨i, x, hx, v, rfl⟩ := A.exists_toTotal_eq w
  obtain ⟨L, hL⟩ := h i x hx t
  rw [hL, (A.chart i).proj_toTotal x hx, (A.chart i).proj_toTotal x hx]

/-- The projection of the homotopy quotients. -/
def IsLinearAction.proj : C(HomotopyQuotient Unit W, HomotopyQuotient Unit (Still B)) :=
  homotopyQuotientMap id (toStill q) h.proj_smul

variable {D' : Set (HomotopyQuotient Unit W)}
  (hD : ∀ p : W × (Unit → NonzeroSeq), toHomotopyQuotient p ∈ D' ↔ p.1 ∈ D)

variable (i k : ℕ)

/-- A chart of the homotopy quotient. -/
def IsLinearAction.quotientChart : OrbiChart h.proj D' m where
  G := (A.chart i).G
  N := (A.chart i).N × Hyperplane k
  act :=
    { toFun := fun γ => ((A.chart i).act γ).prodMap (ContinuousLinearMap.id ℝ _)
      map_one' := by rw [map_one]; rfl
      map_mul' := fun γ γ' => by rw [map_mul]; rfl }
  rep := (A.chart i).rep
  source := (A.chart i).source ×ˢ univ
  isOpen_source := (A.chart i).isOpen_source.prod isOpen_univ
  act_mem γ x hx := ⟨(A.chart i).act_mem γ _ hx.1, mem_univ _⟩
  toBase x := sliceMap (Still B) k ((A.chart i).toBase x.1, x.2)
  continuousOn_toBase := (sliceMap (Still B) k).continuous.comp_continuousOn
    (((A.chart i).continuousOn_toBase.comp continuousOn_fst fun _ hx => hx.1).prodMk
      continuousOn_snd)
  isOpen_image_toBase O hO hOo := by
    have h1 := isOpen_image_prodMap (f' := id) (A.chart i).isOpen_source isOpen_univ
      (A.chart i).isOpen_image_toBase (fun O _ hO => by rwa [image_id]) hO hOo
    exact image_image (sliceMap (Still B) k) _ O ▸ isOpenMap_sliceMap k _ h1
  toBase_eq_iff x hx y hy := by
    refine (injective_sliceMap k).eq_iff.trans (Prod.ext_iff.trans ?_)
    refine (and_congr_left fun _ => (A.chart i).toBase_eq_iff _ hx.1 _ hy.1).trans ?_
    exact ⟨fun ⟨⟨γ, h1⟩, h2⟩ => ⟨γ, Prod.ext h1 h2⟩,
      fun ⟨γ, h⟩ => ⟨⟨γ, congrArg Prod.fst h⟩, (Prod.ext_iff.1 h).2⟩⟩
  toTotal p := sliceMap W k ((A.chart i).toTotal (p.1.1, p.2), p.1.2)
  continuousOn_toTotal := (sliceMap W k).continuous.comp_continuousOn
    (((A.chart i).continuousOn_toTotal.comp (by fun_prop) fun _ hp => ⟨hp.1.1, mem_univ _⟩).prodMk
      (by fun_prop))
  isOpen_image_toTotal O hO hOo := by
    let e : ((A.chart i).N × Hyperplane k) × (Fin (m + 1) → ℂ) ≃ₜ
        ((A.chart i).N × (Fin (m + 1) → ℂ)) × Hyperplane k :=
      { toFun := fun p => ((p.1.1, p.2), p.1.2)
        invFun := fun p => ((p.1.1, p.2), p.1.2)
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    have h1 := isOpen_image_prodMap (f' := id) ((A.chart i).isOpen_source.prod isOpen_univ)
      isOpen_univ (A.chart i).isOpen_image_toTotal (fun O _ hO => by rwa [image_id])
      (O := e '' O) (by
        rintro _ ⟨p, hp, rfl⟩
        exact ⟨⟨(hO hp).1.1, mem_univ _⟩, mem_univ _⟩) (e.isOpenMap _ hOo)
    have h2 := isOpenMap_sliceMap (P := W) k _ h1
    rwa [image_image, image_image] at h2
  toTotal_eq_iff x hx y hy v w := by
    refine (injective_sliceMap k).eq_iff.trans (Prod.ext_iff.trans ?_)
    refine (and_congr_left fun _ => (A.chart i).toTotal_eq_iff _ hx.1 _ hy.1 _ _).trans ?_
    exact ⟨fun ⟨⟨γ, h1, h2⟩, h3⟩ => ⟨γ, Prod.ext h1 h3, h2⟩,
      fun ⟨γ, h1, h2⟩ => ⟨⟨γ, congrArg Prod.fst h1, h2⟩, (Prod.ext_iff.1 h1).2⟩⟩
  proj_toTotal x hx v := congrArg (fun c : B => sliceMap (Still B) k (c, x.2))
    ((A.chart i).proj_toTotal _ hx.1 v)
  exists_toTotal x hx z hz := by
    obtain ⟨⟨w, e⟩, rfl⟩ := Quotient.mk_surjective z
    obtain ⟨t, ht⟩ := toOrbitSpace_eq_iff.1 hz.symm
    have h1 : q (t.1 • w) = (A.chart i).toBase x.1 :=
      (h.proj_smul _ w).trans (congrArg Prod.fst ht)
    obtain ⟨v, hv⟩ := (A.chart i).exists_toTotal _ hx.1 _ h1
    exact ⟨v, toOrbitSpace_eq_iff.2 ⟨t, Prod.ext hv.symm (Prod.ext_iff.1 ht).2⟩⟩
  mem_iff x hx v := (hD _).trans ((A.chart i).mem_iff x.1 hx.1 v)

/-- **The atlas of the homotopy quotient.** -/
def IsLinearAction.quotientAtlas : OrbiAtlas h.proj D' m where
  chart i := h.quotientChart hD i.unpair.1 i.unpair.2
  cover z := by
    obtain ⟨k, ⟨b, n⟩, rfl⟩ := exists_sliceMap z
    obtain ⟨i, x, hx, hb⟩ := A.cover b
    refine ⟨Nat.pair i k, ?_⟩
    rw [Nat.unpair_pair]
    exact ⟨(x, n), ⟨hx, mem_univ _⟩, congrArg (fun c : B => sliceMap (Still B) k (c, n)) hb⟩
  change i j x hx y hy e := by
    obtain ⟨t, h1, h2⟩ := sliceMap_eq_iff.1 e.symm
    obtain ⟨L, hL⟩ := h _ y.1 hy.1 fun _ => t
    obtain ⟨L', hL', hc⟩ := A.change _ _ x.1 hx.1 y.1 hy.1 h1.symm
    refine ⟨L'.comp (L : (Fin (m + 1) → ℂ) →L[ℂ] (Fin (m + 1) → ℂ)), hL'.comp L.injective,
      fun v => sliceMap_eq_iff.2 ⟨t, (hL v).trans (hc _), h2⟩⟩

/-- **The fibres of the homotopy quotient**: with any sequence the vectors of a chart are those of a
chart of the homotopy quotient, up to a linear map. -/
theorem IsLinearAction.exists_toTotal_quotientAtlas {i : ℕ} {x : (A.chart i).N}
    (hx : x ∈ (A.chart i).source) (e : Unit → NonzeroSeq) :
    ∃ j, ∃ y ∈ ((h.quotientAtlas hD).chart j).source,
      ∃ L : (Fin (m + 1) → ℂ) ≃L[ℂ] (Fin (m + 1) → ℂ), ∀ v,
        toHomotopyQuotient ((A.chart i).toTotal (x, v), e) =
          ((h.quotientAtlas hD).chart j).toTotal (y, L v) := by
  obtain ⟨k, hk⟩ : ∃ k, (e ()).1 k ≠ 0 := by
    by_contra! h
    exact (e ()).2 (BoundedContinuousFunction.ext h)
  let t : Unit → ℂˣ := fun _ => (Units.mk0 _ hk)⁻¹
  let n : Hyperplane k := (toSlice k ⟨((A.chart i).toTotal (x, 0), e), hk⟩).2
  obtain ⟨L, hL⟩ := h i x hx t
  refine ⟨Nat.pair i k, ?_⟩
  change ∃ y ∈ (h.quotientChart hD (Nat.pair i k).unpair.1 (Nat.pair i k).unpair.2).source,
    ∃ L : (Fin (m + 1) → ℂ) ≃L[ℂ] (Fin (m + 1) → ℂ), ∀ v, _ =
      (h.quotientChart hD (Nat.pair i k).unpair.1 (Nat.pair i k).unpair.2).toTotal (y, L v)
  rw [Nat.unpair_pair]
  refine ⟨(x, n), ⟨hx, mem_univ _⟩, L, fun v => ?_⟩
  refine (sliceMap_toSlice ⟨((A.chart i).toTotal (x, v), e), hk⟩).symm.trans ?_
  exact congrArg (fun w => sliceMap W k (w, n)) (hL v)

end OpenCochains.OrbiAtlas
