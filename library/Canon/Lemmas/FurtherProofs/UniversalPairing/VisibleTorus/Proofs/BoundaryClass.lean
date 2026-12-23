/-
A first class of a three-manifold that sees one boundary torus.
-/
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Taming.Proofs.EndClasses
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Taming.Proofs.EndClasses.EndInterior
import Canon.Lemmas.Manifold3.Hyperbolisation.ClassVanishingOnTorus
import Canon.Lemmas.FurtherProofs.UniversalPairing.VisibleTorus.AnnulusClass
import Canon.Lemmas.SingularCohomology.EvalLoop
import Canon.Lemmas.TopManifold.LocalConnectivity
import Canon.Lemmas.TopManifold.OrientationChains

/-!
# A class that sees one boundary torus

Let a loop on a boundary torus of a compact oriented three-manifold be freely homotopic to a loop on
another boundary component.  Then a first class of the manifold vanishes on this loop and not on the
torus, and it vanishes on all other boundary components.

## Main results

* `UniversalPairing.exists_class_of_boundary_loop`: the class.
* `UniversalPairing.exists_character_of_class`: its character of the fundamental group.
-/

open Set Topology Module AlgebraicTopology AlgebraicTopology.End TopManifold

namespace UniversalPairing

/-- An element of a free abelian group of rank two has a complement for rational characters. -/
theorem exists_complement_of_mulEquiv {G : Type*} [Group G] (e : G ≃* Multiplicative (ℤ × ℤ))
    {g : G} (hg : g ≠ 1) : ∃ (k : G) (f : Additive G →+ ℚ), f (.ofMul g) = 0 ∧ f (.ofMul k) = 1 ∧
      ∀ f' : Additive G →+ ℚ, f' (.ofMul g) = 0 → f' (.ofMul k) = 0 → f' = 0 := by
  obtain ⟨p, hp⟩ : ∃ p : ℤ × ℤ, e g = .ofAdd p := ⟨(e g).toAdd, rfl⟩
  obtain ⟨a, b⟩ := p
  have hn : (a : ℚ) ^ 2 + (b : ℚ) ^ 2 ≠ 0 := fun h => hg (e.injective (by
    have ha : a = 0 := by
      have : (a : ℚ) = 0 := by nlinarith [sq_nonneg (a : ℚ), sq_nonneg (b : ℚ)]
      exact_mod_cast this
    have hb : b = 0 := by
      have : (b : ℚ) = 0 := by nlinarith [sq_nonneg (a : ℚ), sq_nonneg (b : ℚ)]
      exact_mod_cast this
    rw [hp, ha, hb, map_one]
    rfl))
  let l : ℤ × ℤ →+ ℚ :=
    { toFun := fun q => (a * q.2 - b * q.1) / (a ^ 2 + b ^ 2)
      map_zero' := by simp
      map_add' := fun q r => by simp only [Prod.fst_add, Prod.snd_add, Int.cast_add]; ring }
  let E : Additive G →+ ℤ × ℤ := (AddEquiv.additiveMultiplicative (ℤ × ℤ)).toAddMonoidHom.comp
    (MonoidHom.toAdditive e.toMonoidHom)
  have hE : ∀ x : G, E (.ofMul x) = (e x).toAdd := fun _ => rfl
  refine ⟨e.symm (.ofAdd (-b, a)), l.comp E, ?_, ?_, fun f' h1 h2 => ?_⟩
  · rw [AddMonoidHom.comp_apply, hE, hp]
    show (a * b - b * a : ℚ) / _ = 0
    rw [mul_comm, sub_self, zero_div]
  · rw [AddMonoidHom.comp_apply, hE, e.apply_symm_apply]
    show ((a : ℚ) * (a : ℚ) - b * ((-b : ℤ) : ℚ)) / _ = 1
    rw [Int.cast_neg, mul_neg, sub_neg_eq_add, ← sq, ← sq]
    exact div_self hn
  · let F : ℤ × ℤ →+ ℚ := f'.comp ((MonoidHom.toAdditive e.symm.toMonoidHom).comp
      (AddEquiv.additiveMultiplicative (ℤ × ℤ)).symm.toAddMonoidHom)
    have hF : ∀ x : G, f' (.ofMul x) = F (e x).toAdd := fun x => by
      show _ = f' (.ofMul (e.symm (e x)))
      rw [e.symm_apply_apply]
    have hlin : ∀ q : ℤ × ℤ, F q = q.1 * F (1, 0) + q.2 * F (0, 1) := fun q => by
      rw [← zsmul_eq_mul, ← zsmul_eq_mul, ← map_zsmul, ← map_zsmul, ← map_add]
      congr 1
      ext <;> simp
    rw [hF, hp, toAdd_ofAdd, hlin] at h1
    rw [hF, e.apply_symm_apply, toAdd_ofAdd, hlin] at h2
    push_cast at h1 h2
    have h3 : F (1, 0) = 0 := by
      refine (mul_eq_zero.1 (?_ : ((a : ℚ) ^ 2 + (b : ℚ) ^ 2) * F (1, 0) = 0)).resolve_left hn
      linear_combination a * h1 - b * h2
    have h4 : F (0, 1) = 0 := by
      refine (mul_eq_zero.1 (?_ : ((a : ℚ) ^ 2 + (b : ℚ) ^ 2) * F (0, 1) = 0)).resolve_left hn
      linear_combination b * h1 + a * h2
    refine AddMonoidHom.ext fun x => ?_
    rw [← ofMul_toMul x, hF, hlin, h3, h4, mul_zero, mul_zero, add_zero]
    rfl

/-- The classes of a torus in a surface: a loop that is not null-homotopic in a clopen part with a
free abelian group of rank two has a complement. -/
theorem exists_complement_of_isClopen {V : Type} [TopologicalSpace V] {T : Set V} (hT : IsClopen T)
    (hTp : IsPathConnected T) {x : T} (e : FundamentalGroup T x ≃* Multiplicative (ℤ × ℤ))
    {c : Path x x} (hc : ¬ c.Homotopic (.refl x)) :
    ∃ (d : Path x x) (x₀ : singularCohomologyB ℚ V ℚ 1),
      singularCohomologyB.evalLoop ℚ ℚ (c.map continuous_subtype_val) x₀ = 0 ∧
      singularCohomologyB.evalLoop ℚ ℚ (d.map continuous_subtype_val) x₀ = 1 ∧
      ∀ a : singularCohomologyB ℚ V ℚ 1,
        singularCohomologyB.evalLoop ℚ ℚ (c.map continuous_subtype_val) a = 0 →
        singularCohomologyB.evalLoop ℚ ℚ (d.map continuous_subtype_val) a = 0 →
        ∀ (z : V) (δ : Path z z), (∀ t, δ t ∈ T) → singularCohomologyB.evalLoop ℚ ℚ δ a = 0 := by
  classical
  have := isPathConnected_iff_pathConnectedSpace.1 hTp
  let ι : C(T, V) := ⟨Subtype.val, continuous_subtype_val⟩
  -- the retraction onto the part
  let r₀ : V → T := fun v => if h : v ∈ T then ⟨v, h⟩ else x
  have hin : ∀ v : T, r₀ v = v := fun v => dif_pos v.2
  have hout : ∀ v ∉ T, r₀ v = x := fun v hv => dif_neg hv
  have hr : Continuous r₀ := by
    refine continuous_iff_continuousAt.2 fun v => ?_
    by_cases hv : v ∈ T
    · have h1 : ContinuousOn r₀ T :=
        continuousOn_iff_continuous_domRestrict.2 (continuous_id.congr fun w => (hin w).symm)
      exact h1.continuousAt (hT.isOpen.mem_nhds hv)
    · refine (continuousAt_const (y := x)).congr ?_
      filter_upwards [hT.compl.isOpen.mem_nhds hv] with w hw
      exact (hout w hw).symm
  have hrι : (⟨r₀, hr⟩ : C(V, T)).comp ι = ContinuousMap.id T := ContinuousMap.ext hin
  -- loops and elements of the group
  have hmk : ∀ (δ : Path x x) (a : singularCohomologyB ℚ V ℚ 1),
      singularCohomologyB.evalLoop ℚ ℚ (δ.map continuous_subtype_val) a =
        singularCohomologyOneEquivHom ℚ T ℚ x (singularCohomologyB.map ℚ ℚ 1 ι a)
          (.ofMul (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk δ))) := fun δ a => by
    obtain ⟨φ, hφ⟩ := singularCohomologyB.exists_mk_eq (singularCohomologyB.map ℚ ℚ 1 ι a)
    rw [← singularCohomologyB.evalLoop_map ι, ← hφ]
    rfl
  obtain ⟨k, f, hf0, hf1, hf⟩ := exists_complement_of_mulEquiv e
    (g := FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk c))
    fun h => hc (Path.Homotopic.Quotient.exact h)
  obtain ⟨d, rfl⟩ := Path.Homotopic.Quotient.mk_surjective k
  have hx₀ : singularCohomologyB.map ℚ ℚ 1 ι (singularCohomologyB.map ℚ ℚ 1 ⟨r₀, hr⟩
      ((singularCohomologyOneEquivHom ℚ T ℚ x).symm f)) =
      (singularCohomologyOneEquivHom ℚ T ℚ x).symm f := by
    rw [← LinearMap.comp_apply, ← singularCohomologyB.map_comp, hrι, singularCohomologyB.map_id]
    rfl
  refine ⟨d, singularCohomologyB.map ℚ ℚ 1 ⟨r₀, hr⟩
    ((singularCohomologyOneEquivHom ℚ T ℚ x).symm f), ?_, ?_, fun a h1 h2 z δ hδ => ?_⟩
  · rw [hmk, hx₀, LinearEquiv.apply_symm_apply]
    exact hf0
  · rw [hmk, hx₀, LinearEquiv.apply_symm_apply]
    exact hf1
  · rw [hmk] at h1 h2
    have h3 := (LinearEquiv.map_eq_zero_iff _).1 (hf _ h1 h2)
    let δ' : Path (⟨z, δ.source ▸ hδ 0⟩ : T) ⟨z, δ.source ▸ hδ 0⟩ :=
      ⟨⟨fun t => ⟨δ t, hδ t⟩, δ.continuous.subtype_mk _⟩, Subtype.ext δ.source,
        Subtype.ext δ.target⟩
    change singularCohomologyB.evalLoop ℚ ℚ (δ'.map ι.continuous) a = 0
    rw [← singularCohomologyB.evalLoop_map, h3, map_zero]

/-- Conjugate loops have the same value. -/
theorem evalLoop_eq_of_homotopic_conj {P : Type} [TopologicalSpace P] {x y : P} {c : Path x x}
    {c' : Path y y} {p : Path x y} (h : c.Homotopic (p.trans (c'.trans p.symm)))
    (a : singularCohomologyB ℚ P ℚ 1) :
    singularCohomologyB.evalLoop ℚ ℚ c a = singularCohomologyB.evalLoop ℚ ℚ c' a := by
  obtain ⟨φ, rfl⟩ := singularCohomologyB.exists_mk_eq a
  have hφ : (φ : singularCochain P ℚ 1) ∈ SingularCochain.oneCocycles P ℚ :=
    (SingularCochain.mem_oneCocyclesSubmodule ℚ).1 ((singularCocycles_one_eq ℚ P ℚ).le φ.2)
  rw [singularCohomologyB.evalLoop_mk, singularCohomologyB.evalLoop_mk,
    SingularCochain.map_ofPath_eq_of_homotopic hφ h, SingularCochain.map_ofPath_trans hφ,
    SingularCochain.map_ofPath_trans hφ, SingularCochain.map_ofPath_symm hφ]
  abel

variable {P : Type} [TopologicalSpace P] [CompactSpace P]

/-- **A class that sees one boundary torus.**  Let a loop on a boundary torus be freely homotopic to
a loop on another boundary component.  Then a class vanishes on the loop and on all other boundary
components than the two, and not on the torus. -/
theorem exists_class_of_boundary_loop (hP : IsTopologicalManifold 3 P)
    (o : TopManifold.Orientation 3 P) {x y : boundary 3 P}
    (hx : Nonempty (FundamentalGroup (connectedComponent x) ⟨x, mem_connectedComponent⟩ ≃*
      Multiplicative (ℤ × ℤ)))
    (hxy : y ∉ connectedComponent x) {c : Path x x} {c' : Path y y}
    (hc : ¬ (c.map continuous_subtype_val).Homotopic (.refl (x : P))) {p : Path (x : P) y}
    (h : (c.map continuous_subtype_val).Homotopic
      (p.trans ((c'.map continuous_subtype_val).trans p.symm))) :
    ∃ Ω : singularCohomologyB ℚ P ℚ 1,
      singularCohomologyB.evalLoop ℚ ℚ (c.map continuous_subtype_val) Ω = 0 ∧
      (∃ d : Path x x, singularCohomologyB.evalLoop ℚ ℚ (d.map continuous_subtype_val) Ω = 1) ∧
      ∀ z : boundary 3 P, z ∉ connectedComponent x → z ∉ connectedComponent y → ∀ δ : Path z z,
        singularCohomologyB.evalLoop ℚ ℚ (δ.map continuous_subtype_val) Ω = 0 := by
  have := hP.isTopologicalManifold_boundary.locallyPathConnectedSpace
  have := hP.t2Space
  let ι : C(boundary 3 P, P) := ⟨Subtype.val, continuous_subtype_val⟩
  -- the loop on the torus
  have hin : ∀ {z : boundary 3 P} (δ : Path z z) (t), δ t ∈ connectedComponent z := fun δ t =>
    (isPreconnected_range δ.continuous).subset_connectedComponent ⟨0, δ.source⟩ ⟨t, rfl⟩
  have hT : IsClopen (connectedComponent x) := isClopen_connectedComponent
  obtain ⟨e⟩ := hx
  let c₁ : Path (⟨x, mem_connectedComponent⟩ : connectedComponent x) ⟨x, mem_connectedComponent⟩ :=
    ⟨⟨fun t => ⟨c t, hin c t⟩, c.continuous.subtype_mk _⟩, Subtype.ext c.source,
      Subtype.ext c.target⟩
  obtain ⟨d, x₀, hx₀c, hx₀d, hspan⟩ := exists_complement_of_isClopen hT
    (hT.isOpen.isConnected_iff_isPathConnected.1 isConnected_connectedComponent) e (c := c₁)
    fun h1 => hc ((h1.map (⟨Subtype.val, continuous_subtype_val⟩ :
      C(connectedComponent x, boundary 3 P))).map ι)
  -- the end of the interior
  obtain ⟨β, s, hβ, hclosed, hcpt, hsβ, -⟩ :=
    FloerTheory.BorderedUniqueness.exists_end_interior hP (.refl _)
  have heq : (boundary 3 P)ᶜ = manifoldInterior 3 P :=
    Set.ext fun x => ⟨fun hx _ => hx, fun hx => hx⟩
  obtain ⟨O, hO⟩ : ∃ O : singularChain ↥(boundary 3 P)ᶜ (2 + 1) → ↥(boundary 3 P)ᶜ → Prop,
      IsOrientation O := by
    rw [heq]
    obtain ⟨O, hO, -⟩ := o.exists_isOrientation (d := 2) hP
    exact ⟨O, hO⟩
  have hres : ∀ a ∈ restrictionClasses β 1, ∃ Ω, singularCohomologyB.map ℚ ℚ 1 ι Ω = a := by
    rintro _ ⟨b, rfl⟩
    refine ⟨singularCohomologyB.map ℚ ℚ 1 s b, ?_⟩
    rw [← LinearMap.comp_apply, ← singularCohomologyB.map_comp,
      show s.comp ι = slice β (-1) from ContinuousMap.ext hsβ]
  have : Module.Finite ℚ (singularCohomologyB ℚ P ℚ 1) := by
    obtain ⟨-, -, ⟨_⟩⟩ := isTopologicalManifold_iff_nonempty_chartedSpace.1 hP
    exact singularCohomologyB.finite_one_of_compactSpace ℚ ℚ
      (modelWithCornersEuclideanHalfSpace 3) P
  have : FiniteDimensional ℚ (restrictionClasses β 1) :=
    Submodule.finiteDimensional_of_le (S₂ := LinearMap.range (singularCohomologyB.map ℚ ℚ 1 ι)) hres
  obtain ⟨a, ha, hac, had, ha0⟩ := exists_class_of_loops hβ hO hclosed hcpt
    isClopen_connectedComponent hT
    (connectedComponent_disjoint fun h => hxy (h ▸ mem_connectedComponent))
    (c := c) (c' := c') (hin c) (fun t => (d t).2) (hin c') hspan hx₀c hx₀d fun a ha => by
      obtain ⟨Ω, rfl⟩ := hres a ha
      rw [singularCohomologyB.evalLoop_map, singularCohomologyB.evalLoop_map]
      exact evalLoop_eq_of_homotopic_conj h Ω
  obtain ⟨Ω, rfl⟩ := hres a ha
  have hoff : ∀ {z w : boundary 3 P} (δ : Path z z) (t), z ∉ connectedComponent w →
      δ t ∉ connectedComponent w := fun δ t hz ht => hz
    (connectedComponent_eq ht ▸ connectedComponent_eq (hin δ t) ▸ mem_connectedComponent)
  rw [singularCohomologyB.evalLoop_map] at hac had
  refine ⟨Ω, hac, ⟨_, had⟩, fun z hzx hzy δ => ?_⟩
  rw [← singularCohomologyB.evalLoop_map ι]
  exact ha0 z δ fun t ht => ht.elim (hoff δ t hzy) (hoff δ t hzx)

/-- **The integral character of a class**: it is trivial on the loops on which the class
vanishes. -/
theorem exists_character_of_class [ConnectedSpace P] (hP : IsTopologicalManifold 3 P) (p₀ : P)
    (Ω : singularCohomologyB ℚ P ℚ 1) :
    ∃ χ : FundamentalGroup P p₀ →* Multiplicative ℤ, ∀ (z : P) (q : Path p₀ z) (δ : Path z z),
      χ (FundamentalGroup.fromPath (.mk (q.trans (δ.trans q.symm)))) = 1 ↔
        singularCohomologyB.evalLoop ℚ ℚ δ Ω = 0 := by
  have := hP.t2Space
  have := hP.pathConnectedSpace
  have := hP.locallyPathConnectedSpace
  have : Group.FG (FundamentalGroup P p₀) := hP.semilocallySimplyConnected.fundamentalGroup_fg _
  obtain ⟨N, f, hN, hf⟩ := (singularCohomologyOneEquivHom ℚ P ℚ p₀ Ω).exists_int_of_rat
  refine ⟨f.toMultiplicativeRight, fun z q δ => ?_⟩
  have h1 := singularCohomologyB.evalLoop_eq_equivHom p₀ Ω δ q.symm
  have h2 : FundamentalGroup.fundamentalGroupMulEquivOfPath q.symm
      (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk δ)) =
        FundamentalGroup.fromPath (.mk (q.trans (δ.trans q.symm))) := by
    change FundamentalGroup.fromPath (.mk (q.symm.symm.trans (δ.trans q.symm))) = _
    rw [Path.symm_symm]
  rw [h2] at h1
  rw [h1]
  change f _ = 0 ↔ _
  rw [← Int.cast_eq_zero (α := ℚ), hf, mul_eq_zero]
  exact or_iff_right (Nat.cast_ne_zero.2 hN)

end UniversalPairing
