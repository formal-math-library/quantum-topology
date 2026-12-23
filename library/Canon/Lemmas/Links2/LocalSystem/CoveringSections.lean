import Canon.Lemmas.Links2.LocalSystem.EtaleCovering
import Mathlib.Topology.Covering.AddCircle
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Topology.Instances.AddCircle.Real
import Mathlib.Topology.Sheaves.LocalPredicate

/-!
# The sheaf of sections of a covering space

The continuous sections of a covering space `p : E → X` form a locally constant sheaf of sets. Its
étalé space is `E`.
-/

open CategoryTheory TopologicalSpace Opposite TopCat TopCat.Presheaf Function

universe v

noncomputable section

namespace Published2.LocalSystem

variable {X : TopCat.{v}} {E : Type v} [TopologicalSpace E] {p : E → X}

/-- The sheaf of continuous sections of a map `p : E → X`. -/
abbrev sections (p : E → X) : X.Sheaf (Type v) :=
  subsheafToTypes ((continuousLocal X E).and (isSection p))

/-- The value at `x` of the germ of a section. -/
abbrev value (p : E → X) (x : X) : (sections p).presheaf.stalk x → E :=
  stalkToFiber ((continuousLocal X E).and (isSection p)) x

theorem apply_value (x : X) (g : (sections p).presheaf.stalk x) : p (value p x g) = x := by
  obtain ⟨U, hU, s, rfl⟩ := (sections p).presheaf.exists_germ_eq g
  rw [value, stalkToFiber_germ]
  exact congrFun s.2.2 ⟨x, hU⟩

/-- The value of a germ, as a continuous map from the étalé space of the sheaf of sections. -/
def valueMap (p : E → X) : C((sections p).presheaf.EtaleSpace, E) where
  toFun g := value p g.base g.germ
  continuous_toFun := continuous_def.2 fun W hW => isOpen_etaleSpace_iff.2 fun U s => by
    convert hW.preimage s.2.1 using 1
    ext x
    exact iff_of_eq (congrArg (· ∈ W) (stalkToFiber_germ _ U x.1 x.2 s))

/-- For a covering space, a germ of a section is determined by its value. -/
theorem value_injective (hp : IsCoveringMap p) (x : X) : Injective (value p x) := by
  refine stalkToFiber_injective _ _ fun U V s hs t ht h => ?_
  let W : Opens X := U.1 ⊓ V.1
  have hs' : Continuous fun z : W => s ⟨z, z.2.1⟩ := hs.1.comp (continuous_subtype_val.subtype_mk _)
  have ht' : Continuous fun z : W => t ⟨z, z.2.2⟩ := ht.1.comp (continuous_subtype_val.subtype_mk _)
  have hO := hp.isLocalHomeomorph.isLocallyInjective.isOpen_eqLocus hs' ht'
    (funext fun z => (congrFun hs.2 ⟨z, z.2.1⟩).trans (congrFun ht.2 ⟨z, z.2.2⟩).symm)
  refine ⟨⟨⟨Subtype.val '' _, W.isOpen.isOpenMap_subtype_val _ hO⟩, ⟨⟨x, U.2, V.2⟩, h, rfl⟩⟩,
    homOfLE ?_, homOfLE ?_, ?_⟩
  · rintro _ ⟨z, -, rfl⟩
    exact z.2.1
  · rintro _ ⟨z, -, rfl⟩
    exact z.2.2
  · rintro ⟨_, ⟨z, hz, rfl⟩⟩
    exact hz

/-- For a covering space, every point is the value of a germ of a section. -/
theorem exists_value_eq (hp : IsCoveringMap p) {x : X} {e : E} (he : p e = x) :
    ∃ g, value p x g = e := by
  subst he
  obtain ⟨φ, he, rfl⟩ := hp.isLocalHomeomorph e
  let s : (sections φ).presheaf.obj (op (⟨φ.target, φ.open_target⟩ : Opens X)) :=
    ⟨fun y => φ.symm y, φ.continuousOn_symm.comp_continuous continuous_subtype_val Subtype.prop,
      funext fun y => φ.right_inv y.2⟩
  exact ⟨_, (stalkToFiber_germ _ _ _ (φ.map_source he) s).trans (φ.left_inv he)⟩

/-- The sheaf of sections of a covering space `E` is locally constant: its étalé space is a
covering space. -/
theorem isCoveringMap_base_sections (hp : IsCoveringMap p) :
    IsCoveringMap (EtaleSpace.base (F := (sections p).presheaf)) := by
  refine isCoveringMap_base_of_sections fun x => ?_
  obtain ⟨hd, U, hxU, hU, hpU, H, hH⟩ := hp x
  let s (a : p ⁻¹' {x}) : (sections p).presheaf.obj (op ⟨U, hU⟩) :=
    ⟨fun y => (H.symm (y, a)).1, continuous_subtype_val.comp (H.symm.continuous.comp (by fun_prop)),
      funext fun y => (hH _).symm.trans (by simp)⟩
  refine ⟨⟨U, hU⟩, hxU, p ⁻¹' {x}, s, fun y hy => ?_⟩
  have hs (a : p ⁻¹' {x}) : value p y ((sections p).presheaf.germ ⟨U, hU⟩ y hy (s a)) =
      (H.symm (⟨y, hy⟩, a)).1 := stalkToFiber_germ _ _ _ _ _
  refine ⟨fun a b hab => ?_, fun g => ?_⟩
  · have := (hs a).symm.trans ((congrArg (value p y) hab).trans (hs b))
    exact congrArg Prod.snd (H.symm.injective (Subtype.ext this))
  · have hg : value p y g ∈ p ⁻¹' U :=
      Set.mem_preimage.2 ((apply_value (p := p) y g).symm ▸ hy)
    refine ⟨(H ⟨value p y g, hg⟩).2, value_injective hp y ((hs _).trans ?_)⟩
    have : ((⟨y, hy⟩ : U), (H ⟨value p y g, hg⟩).2) = H ⟨value p y g, hg⟩ :=
      Prod.ext (Subtype.ext ((apply_value y g).symm.trans (hH ⟨value p y g, hg⟩).symm)) rfl
    rw [this, H.symm_apply_apply]

/-- The monodromy of the étalé space of the sheaf of sections of a covering space is the monodromy
of this covering space. -/
theorem value_monodromy (hp : IsCoveringMap p)
    (h : IsCoveringMap (EtaleSpace.base (F := (sections p).presheaf))) {x y : X}
    (γ : Path.Homotopic.Quotient x y) (e : EtaleSpace.base (F := (sections p).presheaf) ⁻¹' {x}) :
    valueMap p (h.monodromy γ e) = hp.monodromy γ ⟨valueMap p e, (apply_value _ _).trans e.2⟩ := by
  obtain ⟨γ⟩ := γ
  let Γ := h.liftPath (γ : C(unitInterval, X)) e (γ.source.trans e.2.symm)
  have hΓ : ∀ t, (Γ t).base = γ t := congrFun (h.liftPath_lifts (γ : C(unitInterval, X)) _ _)
  have h₀ : Γ 0 = e := h.liftPath_zero (γ : C(unitInterval, X)) _ _
  exact congrArg (· 1) ((hp.eq_liftPath_iff' _).2
    ⟨funext fun t => (apply_value _ _).trans (hΓ t), congrArg (valueMap p) h₀⟩ :
      (valueMap p).comp Γ = hp.liftPath γ (valueMap p e) _)

/-- The loop that runs once round the circle `ℝ / ℤ`. -/
def loop : Path (0 : AddCircle (1 : ℝ)) 0 where
  toFun t := ((t : ℝ) : AddCircle (1 : ℝ))
  source' := by simp
  target' := by simp

theorem monodromy_loop (r : ℝ) (hr : (r : AddCircle (1 : ℝ)) = 0) :
    ((AddCircle.isCoveringMap_coe (1 : ℝ)).monodromy (.mk loop) ⟨r, hr⟩ : ℝ) = r + 1 := by
  have e : (⟨fun t => r + t, by fun_prop⟩ : C(unitInterval, ℝ)) =
      (AddCircle.isCoveringMap_coe 1).liftPath loop r (loop.source.trans hr.symm) :=
    ((AddCircle.isCoveringMap_coe 1).eq_liftPath_iff' _).2
      ⟨funext fun t => by simp [hr, loop], by simp⟩
  exact (congrArg (fun Γ : C(unitInterval, ℝ) => Γ 1) e).symm

/-- The sheaf of local inverses of `ℝ → ℝ / ℤ`, a locally constant sheaf on the circle. -/
abbrev circleSheaf : (TopCat.of (AddCircle (1 : ℝ))).Sheaf Type :=
  sections (X := TopCat.of (AddCircle (1 : ℝ))) ((↑) : ℝ → AddCircle (1 : ℝ))

theorem isCoveringMap_circleSheaf : IsCoveringMap (EtaleSpace.base (F := circleSheaf.presheaf)) :=
  isCoveringMap_base_sections (AddCircle.isCoveringMap_coe 1)

end Published2.LocalSystem
