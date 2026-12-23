import Canon.Lemmas.HigherFusion.Ribbon.Bun.Lifts
import Canon.Lemmas.HigherFusion.Ribbon.Bundles.TotalIsomorphisms

/-!
# Isomorphisms of open parts of total spaces

An isomorphism of open parts of the total spaces of two resolved bundles is given by smooth maps of
the unzips over these parts, which are inverse to each other, keep the walls and are compatible with
the link maps.

## Main definitions

* `HigherFusion.WalledBundle.IsLift`: the conditions on such maps of the unzips.

## Main results

* `HigherFusion.WalledBundle.exists_isLift_of_isIsomorphic`
-/

open Set Filter Topology
open scoped ContDiff

noncomputable section

namespace HigherFusion.WalledBundle

open ParameterSpace (cube)
open Region (face lower)

variable {P : ParameterSpace} {n : ℕ} {B B' : WalledBundle P n} {i j : Fin (n + 1)}

variable (B) in
/-- The part of an unzip over the set `O`. -/
def partOver (O : Set (P.Places n)) (j : Fin (n + 1)) :
    Set ((P.prod (cube j)).Points (B.unzip j).dim) :=
  {w | ∃ h : w ∈ (B.unzip j).space, toPlaces (toTotal ⟨w, h⟩) ∈ O}

/-- Two continuous maps of an open part of a face of an unzip are equal if they agree at the points
whose images lie over the stratum. -/
theorem eqOn_overFace {Z : Type*} [TopologicalSpace Z] [T2Space Z] {U : Set (B.overFace i j)}
    (hU : IsOpen U) {f g : B.overFace i j → Z} (hf : ContinuousOn f U) (hg : ContinuousOn g U)
    (h : ∀ x ∈ U, (∀ k, (B.toUnzip i j x).1.2.2 k ∈ Ioc 0 1) → f x = g x) : EqOn f g U := by
  intro x hx
  have hd := (B.dense_overFace i j).open_subset_closure_inter hU hx
  obtain ⟨F, hF⟩ := mem_closure_iff_ultrafilter.1 hd
  have hF' : (F : Filter (B.overFace i j)) ≤ 𝓝[U] x :=
    le_inf hF.2 (le_principal_iff.2 (mem_of_superset hF.1 inter_subset_left))
  refine tendsto_nhds_unique ((hf x hx).mono_left hF') (((hg x hx).mono_left hF').congr' ?_)
  filter_upwards [hF.1] with y hy using (h y hy.1 hy.2).symm

/-- Smooth maps of the unzips over the set `O` to the unzips over the set `O'`, which keep the walls
and are compatible with the link maps. -/
structure IsLift (B B' : WalledBundle P n) (O O' : Set (P.Places n))
    (G : ∀ j : Fin (n + 1), (P.prod (cube j)).Points (B.unzip j).dim → Fin (B'.unzip j).dim → ℝ) :
    Prop where
  isSmoothOn : ∀ j : Fin (n + 1), (P.prod (cube j)).IsSmoothOn (G j) (B.partOver O j)
  mapsTo : ∀ j, ∀ w ∈ B.partOver O j, (G j w, w.2) ∈ B'.partOver O' j
  mem_wall : ∀ j, ∀ w ∈ B.partOver O j, w ∈ (B.unzip j).wall → (G j w, w.2) ∈ (B'.unzip j).wall
  link : ∀ (i j : Fin (n + 1)) (h : i ≤ j), ∀ w ∈ B.partOver O j, w.2.2 ∈ face i j →
    B'.link i j h (G j w, w.2) = G i (B.link i j h w, w.2.1, lower h w.2.2)

variable {O O' : Set (P.Places n)}
  {G : ∀ j : Fin (n + 1), (P.prod (cube j)).Points (B.unzip j).dim → Fin (B'.unzip j).dim → ℝ}

/-- Lifts of a map of total spaces to the unzips are compatible with the link maps. -/
theorem isLift_of_toPlaces (hO : IsOpen (toPlaces ⁻¹' O : Set B.TotalSpace))
    (hG : ∀ j : Fin (n + 1), (P.prod (cube j)).IsSmoothOn (G j) (B.partOver O j))
    {f : P.Places n → Place} (hf : ∀ x ∈ O, x ∈ range (toPlaces (B := B)) → (x.1, f x) ∈ O')
    (h : ∀ j, ∀ w : (B.unzip j).space, toPlaces (toTotal w) ∈ O →
      ∃ h : (G j w, w.1.2) ∈ (B'.unzip j).space, toPlaces (toTotal ⟨_, h⟩) =
        ((toPlaces (toTotal w)).1, f (toPlaces (toTotal w))) ∧
          (w.1 ∈ (B.unzip j).wall → (G j w, w.1.2) ∈ (B'.unzip j).wall)) :
    IsLift B B' O O' G where
  isSmoothOn := hG
  mapsTo j w hw :=
    have ⟨h1, h2, _⟩ := h j ⟨w, hw.1⟩ hw.2
    ⟨h1, h2 ▸ hf _ hw.2 ⟨_, rfl⟩⟩
  mem_wall j w hw := (h j ⟨w, hw.1⟩ hw.2).choose_spec.2
  link i j hij w hw hi := by
    let U : Set (B.overFace i j) := {x | toPlaces (toTotal x.1) ∈ O}
    have hU : IsOpen U := hO.preimage (continuous_toTotal.comp continuous_subtype_val)
    have hG' (j) : ContinuousOn (fun x : (B.unzip j).space => G j x.1)
        {x | toPlaces (toTotal x) ∈ O} :=
      (hG j).continuousOn.comp continuous_subtype_val.continuousOn fun x hx => ⟨x.2, hx⟩
    refine eqOn_overFace (x := ⟨⟨w, hw.1⟩, hij, hi⟩) hU
      (f := fun x => B'.link i j hij (G j x.1.1, x.1.1.2))
      (g := fun x => G i (B.toUnzip i j x).1) ?_ ?_ (fun x hx hxi => ?_) hw.2
    · refine (B'.isLinkMap i j hij).continuousOn_map.comp (((hG' j).comp
        continuous_subtype_val.continuousOn fun x hx => hx).prodMk (by fun_prop)) fun x hx => ?_
      exact ⟨(h j x.1 hx).choose, x.2.2⟩
    · exact (hG' i).comp continuous_toUnzip.continuousOn fun x hx =>
        (congrArg (fun z => toPlaces z ∈ O) (toTotal_toUnzip x.2)).mpr hx
    · obtain ⟨h1, h2, -⟩ := h j x.1 hx
      have hx' : toPlaces (toTotal (B.toUnzip i j x)) ∈ O :=
        (congrArg (fun z => toPlaces z ∈ O) (toTotal_toUnzip x.2)).mpr hx
      obtain ⟨h3, h4, -⟩ := h i (B.toUnzip i j x) hx'
      have h5 : (⟨_, h1⟩ : (B'.unzip j).space) ∈ B'.overFace i j := x.2
      have h6 : toTotal (B'.toUnzip i j ⟨_, h5⟩) = toTotal (⟨_, h3⟩ : (B'.unzip i).space) := by
        refine toPlaces_injective ?_
        rw [toTotal_toUnzip h5, h2, h4, toTotal_toUnzip x.2]
      exact congrArg (fun y => y.1.1) (injOn_toTotal (x₁ := B'.toUnzip i j ⟨_, h5⟩) hxi
        (x₂ := ⟨_, h3⟩) hxi h6)

/-- A map of the unzip that lifts the identity is the identity. -/
theorem eq_of_toTotal (hO : IsOpen (toPlaces ⁻¹' O : Set B.TotalSpace))
    {F : (P.prod (cube j)).Points (B.unzip j).dim → Fin (B.unzip j).dim → ℝ}
    (hF : ContinuousOn F (B.partOver O j))
    (h : ∀ w : (B.unzip j).space, toPlaces (toTotal w) ∈ O →
      ∃ h : (F w, w.1.2) ∈ (B.unzip j).space, toTotal ⟨_, h⟩ = toTotal w)
    {w : (P.prod (cube j)).Points (B.unzip j).dim} (hw : w ∈ B.partOver O j) : F w = w.1 := by
  let U : Set (B.overFace j j) := {x | toPlaces (toTotal x.1) ∈ O}
  have hU : IsOpen U := hO.preimage (continuous_toTotal.comp continuous_subtype_val)
  refine eqOn_overFace (x := ⟨⟨w, hw.1⟩, mem_overFace_self _⟩) hU
    (f := fun x => F x.1.1) (g := fun x => x.1.1.1) ?_ (by fun_prop) (fun x hx hxi => ?_) hw.2
  · exact hF.comp (by fun_prop) fun x hx => ⟨x.1.2, hx⟩
  · obtain ⟨h1, h2⟩ := h x.1 hx
    exact congrArg (fun y => y.1.1) (injOn_toTotal (x₁ := ⟨_, h1⟩) hxi (x₂ := x.1) hxi h2)

/-- **An isomorphism of open parts of the total spaces of two bundles is given by maps of the unzips
that are inverse to each other.** -/
theorem exists_isLift_of_isIsomorphic [FiniteDimensional ℝ P.Vec]
    (hO : B.smoothSpace.IsOpen O) (hO' : B'.smoothSpace.IsOpen O')
    (h : (B.smoothSpace.inter O).IsIsomorphic (B'.smoothSpace.inter O')) :
    ∃ G H, IsLift B B' O O' G ∧ IsLift B' B O' O H ∧
      (∀ j, ∀ w ∈ B.partOver O j, H j (G j w, w.2) = w.1) ∧
        ∀ j, ∀ w ∈ B'.partOver O' j, G j (H j w, w.2) = w.1 := by
  have key {B B' : WalledBundle P n} {O O' : Set (P.Places n)} {f : P.Places n → Place}
      (hO : B.smoothSpace.IsOpen O)
      (hf : (B.smoothSpace.inter O).IsSmoothMap (B'.smoothSpace.inter O') f) :
      ∃ G : ∀ j : Fin (n + 1), (P.prod (cube j)).Points (B.unzip j).dim →
          Fin (B'.unzip j).dim → ℝ, IsLift B B' O O' G ∧
        ∀ j, ∀ w : (B.unzip j).space, toPlaces (toTotal w) ∈ O →
          ∃ h : (G j w, w.1.2) ∈ (B'.unzip j).space, toPlaces (toTotal ⟨_, h⟩) =
            ((toPlaces (toTotal w)).1, f (toPlaces (toTotal w))) := by
    have hf' : (B.smoothSpace.inter O).IsSmoothMap B'.smoothSpace f :=
      ⟨hf.eq_default, fun x hx => (hf.mapsTo x hx).1, fun x hx => (hf.mapsTo_wall x hx).1,
        fun j k c hc => (hf.map_mem j k c hc).1⟩
    choose G hG hG' using fun j => exists_isSmoothOn_lift hO hf' j
    exact ⟨G, isLift_of_toPlaces (isOpen_smoothSpace_iff.1 hO) hG
      (fun x hx hx' => (hf.mapsTo x ⟨hx', hx⟩).2) hG', fun j w hw =>
        (hG' j w hw).imp fun _ h => h.1⟩
  obtain ⟨f, g, hf, hg, hgf, hfg⟩ := h
  obtain ⟨G, hG, hG'⟩ := key hO hf
  obtain ⟨H, hH, hH'⟩ := key hO' hg
  have inv {B B' : WalledBundle P n} {O O' : Set (P.Places n)} {f g : P.Places n → Place}
      {G : ∀ j : Fin (n + 1), (P.prod (cube j)).Points (B.unzip j).dim → Fin (B'.unzip j).dim → ℝ}
      {H : ∀ j : Fin (n + 1), (P.prod (cube j)).Points (B'.unzip j).dim → Fin (B.unzip j).dim → ℝ}
      (hO : B.smoothSpace.IsOpen O) (hG : IsLift B B' O O' G) (hH : IsLift B' B O' O H)
      (hG' : ∀ j, ∀ w : (B.unzip j).space, toPlaces (toTotal w) ∈ O →
          ∃ h : (G j w, w.1.2) ∈ (B'.unzip j).space, toPlaces (toTotal ⟨_, h⟩) =
            ((toPlaces (toTotal w)).1, f (toPlaces (toTotal w))))
      (hH' : ∀ j, ∀ w : (B'.unzip j).space, toPlaces (toTotal w) ∈ O' →
          ∃ h : (H j w, w.1.2) ∈ (B.unzip j).space, toPlaces (toTotal ⟨_, h⟩) =
            ((toPlaces (toTotal w)).1, g (toPlaces (toTotal w))))
      (hgf : ∀ x ∈ (B.smoothSpace.inter O).space, g (x.1, f x) = x.2) (j : Fin (n + 1))
      (w : (P.prod (cube j)).Points (B.unzip j).dim) (hw : w ∈ B.partOver O j) :
      H j (G j w, w.2) = w.1 := by
    refine eq_of_toTotal (isOpen_smoothSpace_iff.1 hO) (F := fun w => H j (G j w, w.2)) ?_
      (fun w hw => ?_) hw
    · exact (hH.isSmoothOn j).continuousOn.comp ((hG.isSmoothOn j).continuousOn.prodMk
        continuousOn_snd) (hG.mapsTo j)
    · obtain ⟨h1, h2⟩ := hG' j w hw
      obtain ⟨h3, h4⟩ := hH' j ⟨_, h1⟩ (hG.mapsTo j w ⟨w.2, hw⟩).2
      refine ⟨h3, toPlaces_injective (h4.trans ?_)⟩
      rw [h2]
      exact Prod.ext rfl (hgf _ ⟨⟨_, rfl⟩, hw⟩)
  exact ⟨G, H, hG, hH, inv hO hG hH hG' hH' hgf, inv hO' hH hG hH' hG' hfg⟩

end HigherFusion.WalledBundle

end
