import Canon.Lemmas.FurtherTheory.StolzTeichner.Bump

/-!
# Morphisms from homomorphisms of global functions

A homomorphism between the algebras of global functions of two supermanifolds that is compatible
with a map of their points is the pullback along a morphism.

## Main results

* `FurtherTheory.CSManifold.exists_onGlobal_eq`: the morphism.
-/

open TopologicalSpace Set

noncomputable section

universe u

namespace FurtherTheory.CSManifold

variable {M N : CSManifold.{u}}

/-- Functions that agree near every point are equal. -/
theorem eq_of_locally_eq {U : Opens M.space} {a b : M.functions U} (h : ∀ x ∈ U,
    ∃ (V : Opens M.space) (hV : V ≤ U), x ∈ V ∧ M.restrict hV a = M.restrict hV b) : a = b := by
  choose V hV hx he using fun x : U => h x.1 x.2
  have hU : U = iSup V := le_antisymm (fun x hx' => Opens.mem_iSup.2 ⟨⟨x, hx'⟩, hx _⟩) (iSup_le hV)
  have key : M.restrict hU.ge a = M.restrict hU.ge b := M.ext_restrict fun x => by
    rw [M.restrict_restrict, M.restrict_restrict, he]
  have := congrArg (M.restrict hU.le) key
  rwa [M.restrict_restrict, M.restrict_restrict, M.restrict_refl, M.restrict_refl] at this

/-- An invertible function does not have the value zero. -/
theorem HasValue.ne_zero {U : Opens M.space} {a : M.functions U} (ha : IsUnit a) {x : M.space}
    (hx : x ∈ U) {c : ℂ} (h : M.HasValue a x c) : c ≠ 0 := by
  obtain ⟨t, ht⟩ := M.locallyTrivial x
  rw [← (hasValue_iff t ht hx).1 h]
  exact ((ha.map (t.eval ht hx)).map ExteriorAlgebra.algebraMapInv).ne_zero

/-- A function with a value other than zero is invertible near the point. -/
theorem HasValue.exists_isUnit {U : Opens M.space} {a : M.functions U} {x : M.space} {c : ℂ}
    (h : M.HasValue a x c) (hc : c ≠ 0) : ∃ (V : Opens M.space) (hV : V ≤ U), x ∈ V ∧
      IsUnit (M.restrict hV a) := by
  obtain ⟨V, hV, hx, hu⟩ := h 0 hc.symm
  rw [map_zero, sub_zero] at hu
  exact ⟨V, hV, hx, hu⟩

section

variable {F : ComplexSuperalgebra.Hom (N.functions ⊤) (M.functions ⊤)} {φ : M.space → N.space}

/-- A map of points with which a homomorphism of global functions is compatible is continuous. -/
theorem continuous_of_hasValue_map (hF : ∀ a x c, N.HasValue a (φ x) c → M.HasValue (F a) x c) :
    Continuous φ := by
  refine continuous_def.2 fun V hV => isOpen_iff_mem_nhds.2 fun x hx => ?_
  obtain ⟨a, V₁, W, hx₁, -, hW, h₁, h₀⟩ := N.exists_bump (U := ⟨V, hV⟩) hx
  have hv : N.HasValue a (φ x) 1 := (hasValue_restrict_iff le_top hx₁).1 <| by
    obtain ⟨t, ht⟩ := N.locallyTrivial (φ x)
    rw [hasValue_iff t ht hx₁, h₁, map_one, map_one]
  obtain ⟨O, hO, hxO, hu⟩ := (hF a x 1 hv).exists_isUnit one_ne_zero
  refine Filter.mem_of_superset (O.2.mem_nhds hxO) fun z hz => ?_
  refine (hW.ge (trivial : φ z ∈ (⊤ : Opens N.space))).resolve_right fun hzW => ?_
  have hv₀ : N.HasValue a (φ z) 0 := (hasValue_restrict_iff le_top hzW).1 <| by
    obtain ⟨t, ht⟩ := N.locallyTrivial (φ z)
    rw [hasValue_iff t ht hzW, h₀, map_zero, map_zero]
  exact ((hasValue_restrict_iff hO hz).2 (hF a z 0 hv₀)).ne_zero hu hz rfl

end

variable {F : ComplexSuperalgebra.Hom (N.functions ⊤) (M.functions ⊤)} {φ : C(M.space, N.space)}

/-- Where a function vanishes, so does its image. -/
theorem restrict_map_eq_zero (hF : ∀ a x c, N.HasValue a (φ x) c → M.HasValue (F a) x c)
    {V : Opens N.space} {a : N.functions ⊤} (ha : N.restrict (le_top : V ≤ ⊤) a = 0) :
    M.restrict (le_top : Opens.comap φ V ≤ ⊤) (F a) = 0 := by
  refine eq_of_locally_eq fun x hx => ?_
  obtain ⟨b, V₁, W, hx₁, -, hW, h₁, h₀⟩ := N.exists_bump (U := V) hx
  have hab : a * b = 0 := eq_of_locally_eq fun z _ => by
    rcases hW.ge (trivial : z ∈ (⊤ : Opens N.space)) with hz | hz
    · exact ⟨V, le_top, hz, by rw [map_mul, ha, zero_mul, map_zero]⟩
    · exact ⟨W, le_top, hz, by rw [map_mul, h₀, mul_zero, map_zero]⟩
  have hv : N.HasValue b (φ x) 1 := (hasValue_restrict_iff le_top hx₁).1 <| by
    obtain ⟨t, ht⟩ := N.locallyTrivial (φ x)
    rw [hasValue_iff t ht hx₁, h₁, map_one, map_one]
  obtain ⟨O, hO, hxO, hu⟩ := (hF b x 1 hv).exists_isUnit one_ne_zero
  refine ⟨O ⊓ Opens.comap φ V, inf_le_right, ⟨hxO, hx⟩, ?_⟩
  have h := congrArg (M.restrict hO) (congrArg F hab)
  rw [map_mul, map_mul, map_zero, map_zero] at h
  have := congrArg (M.restrict (inf_le_left : O ⊓ Opens.comap φ V ≤ O)) (hu.mul_left_eq_zero.1 h)
  rw [M.restrict_restrict, map_zero] at this
  rw [M.restrict_restrict, map_zero, this]

/-- The pullback of a function on an open set is determined by the functions on the whole
supermanifold that agree with it on smaller open sets. -/
theorem existsUnique_pullback (hF : ∀ a x c, N.HasValue a (φ x) c → M.HasValue (F a) x c)
    {V : Opens N.space} (g : N.functions V) : ∃! b : M.functions (Opens.comap φ V),
      ∀ (c : N.functions ⊤) (V' : Opens N.space) (h : V' ≤ V),
        N.restrict le_top c = N.restrict h g →
          M.restrict (OrderHomClass.mono (Opens.comap φ) h) b = M.restrict le_top (F c) := by
  have hloc : ∀ (c c' : N.functions ⊤) (V' : Opens N.space),
      N.restrict (le_top : V' ≤ ⊤) c = N.restrict le_top c' →
        M.restrict (le_top : Opens.comap φ V' ≤ ⊤) (F c) = M.restrict le_top (F c') :=
    fun c c' V' h => by
      have := restrict_map_eq_zero hF (V := V') (a := c - c') (by rw [map_sub, h, sub_self])
      rwa [map_sub, map_sub, sub_eq_zero] at this
  choose c V' hV' hx hc using fun x : Opens.comap φ V => N.exists_restrict_eq x.2 g
  let O : Opens.comap φ V → Opens M.space := fun x => Opens.comap φ (V' x)
  have hO : iSup O = Opens.comap φ V := le_antisymm
    (iSup_le fun x => OrderHomClass.mono (Opens.comap φ) (hV' x))
    (fun x hx' => Opens.mem_iSup.2 (show ∃ i, x ∈ O i from ⟨⟨x, hx'⟩, hx ⟨x, hx'⟩⟩))
  obtain ⟨b, hb, -⟩ := M.glue O (fun x => M.restrict le_top (F (c x))) fun x y => by
    rw [M.restrict_restrict, M.restrict_restrict]
    refine hloc (c x) (c y) (V' x ⊓ V' y) ?_
    rw [← N.restrict_restrict inf_le_left le_top, hc, ← N.restrict_restrict inf_le_right le_top, hc,
      N.restrict_restrict, N.restrict_restrict]
  refine ⟨M.restrict hO.ge b, fun a U h ha => eq_of_locally_eq fun x hx' => ?_, fun b' hb' => ?_⟩
  · let y : Opens.comap φ V := ⟨x, h hx'⟩
    refine ⟨Opens.comap φ (V' y ⊓ U), OrderHomClass.mono (Opens.comap φ) inf_le_right,
      ⟨hx y, hx'⟩, ?_⟩
    rw [M.restrict_restrict, M.restrict_restrict, M.restrict_restrict,
      ← M.restrict_restrict (OrderHomClass.mono (Opens.comap φ) inf_le_left) (le_iSup O y), hb,
      M.restrict_restrict]
    refine hloc (c y) a (V' y ⊓ U) ?_
    rw [← N.restrict_restrict inf_le_left le_top, hc, ← N.restrict_restrict inf_le_right le_top, ha,
      N.restrict_restrict, N.restrict_restrict]
  · refine eq_of_locally_eq fun x hx' =>
      ⟨O ⟨x, hx'⟩, _, hx _, (hb' _ _ (hV' ⟨x, hx'⟩) (hc _)).trans ?_⟩
    rw [M.restrict_restrict, hb]

/-- A homomorphism of global functions that is compatible with a map of points is the pullback along
a morphism. -/
theorem exists_onGlobal_eq (F : ComplexSuperalgebra.Hom (N.functions ⊤) (M.functions ⊤))
    (φ : M.space → N.space) (hF : ∀ a x c, N.HasValue a (φ x) c → M.HasValue (F a) x c) :
    ∃ f : Hom M N, (∀ x, f x = φ x) ∧ ∀ a, f.onGlobal a = F a := by
  let ψ : C(M.space, N.space) := ⟨φ, continuous_of_hasValue_map hF⟩
  choose P hP _ using fun V (g : N.functions V) => existsUnique_pullback (φ := ψ) hF g
  have key : ∀ {V} (g : N.functions V) (b : M.functions (Opens.comap ψ V)),
      (∀ x ∈ Opens.comap ψ V, ∃ (c : N.functions ⊤) (V' : Opens N.space) (h : V' ≤ V), ψ x ∈ V' ∧
        N.restrict le_top c = N.restrict h g ∧
          M.restrict (OrderHomClass.mono (Opens.comap ψ) h) b = M.restrict le_top (F c)) →
      P V g = b := fun g b h => eq_of_locally_eq fun x hx => by
    obtain ⟨c, V', hV', hx', hc, hb⟩ := h x hx
    exact ⟨Opens.comap ψ V', _, hx', (hP _ g c V' hV' hc).trans hb.symm⟩
  have hglob : ∀ V (a : N.functions ⊤), P V (N.restrict le_top a) = M.restrict le_top (F a) :=
    fun V a => key _ _ fun x hx => ⟨a, V, le_rfl, hx, (N.restrict_refl _ _).symm,
      M.restrict_refl _ _⟩
  have hloc : ∀ {V} (g g' : N.functions V), ∀ x ∈ Opens.comap ψ V,
      ∃ (c c' : N.functions ⊤) (V' : Opens N.space) (h : V' ≤ V), ψ x ∈ V' ∧
        N.restrict le_top c = N.restrict h g ∧ N.restrict le_top c' = N.restrict h g' :=
    fun {V} g g' x hx => by
      obtain ⟨c, V₁, h₁, hx₁, e₁⟩ := N.exists_restrict_eq hx g
      obtain ⟨c', V₂, h₂, hx₂, e₂⟩ := N.exists_restrict_eq hx g'
      refine ⟨c, c', V₁ ⊓ V₂, inf_le_left.trans h₁, ⟨hx₁, hx₂⟩, ?_, ?_⟩
      · rw [← N.restrict_restrict inf_le_left le_top, e₁, N.restrict_restrict]
      · rw [← N.restrict_restrict inf_le_right le_top, e₂, N.restrict_restrict]
  have hres : ∀ {V V' : Opens N.space} (h : V ≤ V') (a : N.functions V'), P V (N.restrict h a) =
      M.restrict (OrderHomClass.mono (Opens.comap ψ) h) (P V' a) := fun {V V'} h a => by
    refine key (N.restrict h a) _ fun x hx => ?_
    obtain ⟨c, V₁, h₁, hx₁, e⟩ := N.exists_restrict_eq (x := ψ x) hx (N.restrict h a)
    refine ⟨c, V₁, h₁, hx₁, e, ?_⟩
    rw [N.restrict_restrict] at e
    exact (M.restrict_restrict _ _ _).trans (hP V' a c V₁ (h₁.trans h) e)
  let f : Hom M N :=
    { toContinuousMap := ψ
      pullback := fun V =>
        { toFun := P V
          map_one' := by simpa only [map_one] using hglob V 1
          map_mul' := fun g g' => key _ _ fun x hx => by
            obtain ⟨c, c', V', h, hx', e, e'⟩ := hloc g g' x hx
            refine ⟨c * c', V', h, hx', by rw [map_mul, map_mul, e, e'], ?_⟩
            rw [map_mul, map_mul, map_mul, hP _ _ _ _ _ e, hP _ _ _ _ _ e']
          map_zero' := by simpa only [map_zero] using hglob V 0
          map_add' := fun g g' => key _ _ fun x hx => by
            obtain ⟨c, c', V', h, hx', e, e'⟩ := hloc g g' x hx
            refine ⟨c + c', V', h, hx', by rw [map_add, map_add, e, e'], ?_⟩
            rw [map_add, map_add, map_add, hP _ _ _ _ _ e, hP _ _ _ _ _ e']
          commutes' := fun z => by simpa only [AlgHom.commutes] using hglob V (algebraMap ℂ _ z)
          map_parity := fun g => key _ _ fun x hx => by
            obtain ⟨c, -, V', h, hx', e, -⟩ := hloc g g x hx
            refine ⟨(N.functions ⊤).parity c, V', h, hx', ?_, ?_⟩
            · rw [(N.restrict _).map_parity, (N.restrict _).map_parity, e]
            · rw [(M.restrict _).map_parity, F.map_parity, (M.restrict _).map_parity]
              exact congrArg _ (hP _ _ _ _ _ e) }
      pullback_restrict := hres }
  refine ⟨f, fun _ => rfl, fun a => ?_⟩
  have := congrArg (M.restrict (map_top (Opens.comap ψ)).ge) (hglob ⊤ a)
  rw [N.restrict_refl, M.restrict_restrict, M.restrict_refl] at this
  exact this

end FurtherTheory.CSManifold

end
