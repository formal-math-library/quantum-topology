import Canon.Lemmas.FurtherTheory.StolzTeichner.CoreComponents
import Canon.Lemmas.FurtherTheory.StolzTeichner.CoveringProducts

/-!
# Labels of components

A finite set `F` of labels gives a finite covering of the parameter space of a bordism: its points
over a parameter are the ways to label the components of the core by elements of `F`.

## Main definitions

* `FurtherTheory.Bordism.labels B F`: the covering.
-/

open TopologicalSpace Set Filter
open scoped Topology

noncomputable section

namespace FurtherTheory.Bordism

variable {S : CSManifold.{0}} {Y₀ Y₁ : Collar S} (B : Bordism Y₀ Y₁) (F : Type)

/-- The part of the core over a set of parameters. -/
abbrev CoreOver (U : Opens S.space) : Type := {x : B.core // B.surface.proj x ∈ U}

/-- The core over one parameter. -/
abbrev CoreAt (s : S.space) : Type := {x : B.core // B.surface.proj x = s}

variable {B F}

/-- The inclusion of the core over one parameter. -/
def CoreAt.over {U : Opens S.space} {s : U} (x : B.CoreAt s) : B.CoreOver U :=
  ⟨x.1, x.2.symm ▸ s.2⟩

/-- The label of a point of the core. -/
def labelAt {U : Opens S.space} (σ : ∀ s : U, B.CoreAt s → F) (x : B.CoreOver U) : F :=
  σ ⟨B.surface.proj x.1, x.2⟩ ⟨x.1, rfl⟩

theorem labelAt_eq {U : Opens S.space} (σ : ∀ s : U, B.CoreAt s → F) (s : U) (x : B.CoreAt s) :
    labelAt σ x.over = σ s x := by
  obtain ⟨s, hs⟩ := s
  obtain ⟨x, h⟩ := x
  dsimp only at h
  subst h
  rfl

/-- Labellings over an open set that agree over a parameter agree near it. -/
theorem eventually_labelAt_eq {U : Opens S.space} {σ τ : ∀ s : U, B.CoreAt s → F}
    (hσ : IsLocallyConstant (labelAt σ)) (hτ : IsLocallyConstant (labelAt τ)) {s : U}
    (h : σ s = τ s) : ∀ᶠ t in 𝓝 s.1, ∀ ht : t ∈ U, σ ⟨t, ht⟩ = τ ⟨t, ht⟩ := by
  obtain ⟨G, hG, hG'⟩ := isOpen_induced_iff.1 ((hσ.prodMk hτ) {p | p.1 = p.2})
  have h' : ∀ᶠ t in 𝓝 s.1, ∀ x ∈ (fun x : B.core => B.surface.proj x) ⁻¹' {t}, x ∈ G :=
    B.isProperMap_core.isClosedMap.eventually_nhds_fiber s.1 fun x hx => by
      let y : B.CoreAt s := ⟨x, hx⟩
      exact hG.mem_nhds ((Set.ext_iff.1 hG' y.over).2
        ((labelAt_eq σ s y).trans ((congrFun h y).trans (labelAt_eq τ s y).symm)))
  filter_upwards [h'] with t h' ht
  refine funext fun x => (labelAt_eq σ ⟨t, ht⟩ x).symm.trans (Eq.trans ?_ (labelAt_eq τ ⟨t, ht⟩ x))
  exact (Set.ext_iff.1 hG' x.over).1 (h' x.1 x.2)

/-- The labelling of the core given by a map to a finite set and labels of its elements. -/
def labelling {V : Opens S.space} {n : ℕ} (κ : LocallyConstant (B.CoreOver V) (Fin n))
    (g : Fin n → F) (t : V) : {l : B.CoreAt t → F // IsLocallyConstant l} :=
  ⟨fun x => g (κ x.over), (κ.isLocallyConstant.comp g).comp_continuous
    (continuous_subtype_val.subtype_mk _)⟩

theorem bijective_labelling {V : Opens S.space} {n : ℕ}
    {κ : LocallyConstant (B.CoreOver V) (Fin n)} (t : V)
    (h : ∀ k, IsConnected {x | B.surface.proj x.1 = t ∧ κ x = k}) :
    Function.Bijective fun g : Fin n → F => labelling κ g t := by
  choose x hx using fun k => (h k).nonempty
  refine ⟨fun g g' e => funext fun k => ?_, fun l => ⟨fun k => l.1 ⟨(x k).1, (hx k).1⟩,
    Subtype.ext (funext fun y => ?_)⟩⟩
  · have h' := congrFun (congrArg Subtype.val e) ⟨(x k).1, (hx k).1⟩
    exact (congrArg g (hx k).2).symm.trans (h'.trans (congrArg g' (hx k).2))
  · let i : {x | B.surface.proj x.1 = t ∧ κ x = κ y.over} → B.CoreAt t := fun x => ⟨x.1.1, x.2.1⟩
    have hi : Continuous i := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
    have := Subtype.preconnectedSpace (h (κ y.over)).isPreconnected
    exact (l.2.comp_continuous hi).apply_eq_of_preconnectedSpace ⟨x _, hx _⟩ ⟨y.over, y.2, rfl⟩

variable (B F) in
/-- The labellings of the components of the core, as a finite covering. -/
def labels [Finite F] : FiniteCovering S where
  fibre s := {l : B.CoreAt s → F // IsLocallyConstant l}
  IsSection σ := IsLocallyConstant (labelAt fun s => (σ s).1)
  isSection_restrict {U _} h _ hσ :=
    hσ.comp_continuous (continuous_subtype_val.subtype_mk fun x : B.CoreOver U => h x.2)
  eq_near {U σ τ} hσ hτ s h := by
    obtain ⟨W, hW, ho, hs⟩ := eventually_nhds_iff.1
      (eventually_labelAt_eq hσ hτ (congrArg Subtype.val h))
    exact ⟨⟨W, ho⟩, hs, fun t ht => Subtype.ext (hW t ht t.2)⟩
  exists_frame s := by
    obtain ⟨V, hs, n, κ, h⟩ := B.exists_components s
    obtain ⟨m, ⟨e⟩⟩ := Finite.exists_equiv_fin (Fin n → F)
    exact ⟨V, hs, m, fun i => labelling κ (e.symm i), fun i => κ.isLocallyConstant.comp (e.symm i),
      fun t => (bijective_labelling t (h t t.2)).comp e.symm.bijective⟩

end FurtherTheory.Bordism

end
