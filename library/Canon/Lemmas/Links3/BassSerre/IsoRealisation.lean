/-
Isomorphic graphs of groups have the same realisations.
-/
import Canon.Lemmas.Links3.BassSerre.AdjustRealisation
import Canon.Lemmas.Links3.BassSerre.Structure
import Canon.Published3.BassSerre.Iso

/-!
# Isomorphic graphs of groups have the same realisations

* `Published3.BassSerre.Iso.pullback`: a realisation of a graph of groups gives one of every
  isomorphic graph of groups.
* `Published3.BassSerre.Iso.nonempty_mulEquiv`: isomorphic graphs of groups have isomorphic
  fundamental groups.
-/

universe u

namespace Published3.BassSerre

variable {Γ Γ' : BassSerre.GraphOfGroups.{u}} {T' : Set Γ'.E} {G V : Type*} [Group G]
  [MulAction G V] {X : SimpleGraph V}

namespace Realisation

variable (R : Realisation Γ' T' G X)

/-- The element of an edge that is run in a given direction. -/
def letter : Γ'.E × Bool → G
  | (e, true) => R.γ e
  | (e, false) => (R.γ e)⁻¹

theorem letter_not (e : Γ'.E) (b : Bool) : R.letter (e, !b) = (R.letter (e, b))⁻¹ := by
  cases b
  · exact (inv_inv _).symm
  · rfl

/-- The value of an element of the group of a vertex. -/
def value (x : Σ v, Γ'.vertexGroup v) : G :=
  R.vertexIso x.1 x.2

theorem value_injective {v : Γ'.V} {g h : Γ'.vertexGroup v}
    (hgh : R.value ⟨v, g⟩ = R.value ⟨v, h⟩) : g = h :=
  (R.vertexIso v).injective (Subtype.ext hgh)

theorem value_smul (x : Σ v, Γ'.vertexGroup v) : R.value x • R.vertex x.1 = R.vertex x.1 :=
  (R.vertexIso x.1 x.2).2

theorem value_mul {v : Γ'.V} (g h : Γ'.vertexGroup v) :
    R.value ⟨v, g * h⟩ = R.value ⟨v, g⟩ * R.value ⟨v, h⟩ :=
  congrArg Subtype.val (map_mul (R.vertexIso v) g h)

theorem value_inv {v : Γ'.V} (g : Γ'.vertexGroup v) :
    R.value ⟨v, g⁻¹⟩ = (R.value ⟨v, g⟩)⁻¹ :=
  congrArg Subtype.val (map_inv (R.vertexIso v) g)

theorem exists_value {v : Γ'.V} {g : G} (hg : g • R.vertex v = R.vertex v) :
    ∃ h, R.value ⟨v, h⟩ = g := by
  obtain ⟨h, hh⟩ := (R.vertexIso v).surjective ⟨g, hg⟩
  exact ⟨h, congrArg Subtype.val hh⟩

/-- The two homomorphisms of the group of an edge differ by the conjugation with the letter. -/
theorem value_edgeHom_not (e : Γ'.E) (b : Bool) (c : Γ'.edgeGroup e) :
    R.value ⟨_, edgeHom (e, !b) c⟩ =
      (R.letter (e, b))⁻¹ * R.value ⟨_, edgeHom (e, b) c⟩ * R.letter (e, b) := by
  have h := R.map_ω e c
  cases b
  · show R.value ⟨_, Γ'.α e c⟩ = (R.γ e)⁻¹⁻¹ * R.value ⟨_, Γ'.ω e c⟩ * (R.γ e)⁻¹
    rw [show R.value ⟨_, Γ'.ω e c⟩ = (R.γ e)⁻¹ * R.value ⟨_, Γ'.α e c⟩ * R.γ e from h]
    simp [mul_assoc]
  · exact h

/-- The group of an edge with a direction is the stabilizer of the chosen edge. -/
theorem mem_range_edgeHom (d : Γ'.E × Bool) (g : Γ'.vertexGroup (source d)) :
    (∃ c, edgeHom d c = g) ↔
      R.value ⟨_, g⟩ • R.letter d • R.vertex (target d) = R.letter d • R.vertex (target d) := by
  obtain ⟨e, _ | _⟩ := d
  · have key : ∀ c, R.value ⟨_, edgeHom (e, false) c⟩ =
        (R.γ e)⁻¹ * R.value ⟨_, edgeHom (e, true) c⟩ * R.γ e := R.value_edgeHom_not e true
    show _ ↔ R.value ⟨_, g⟩ • (R.γ e)⁻¹ • R.vertex (Γ'.tail e) = (R.γ e)⁻¹ • R.vertex (Γ'.tail e)
    constructor
    · rintro ⟨c, rfl⟩
      rw [key, mul_smul, mul_smul, smul_inv_smul]
      exact congrArg _ (R.value_smul ⟨_, Γ'.α e c⟩)
    · intro h
      obtain ⟨j, hj⟩ := R.exists_value (g := R.γ e * R.value ⟨_, g⟩ * (R.γ e)⁻¹)
        (v := Γ'.tail e) (by rw [mul_smul, mul_smul, h, smul_inv_smul])
      obtain ⟨c, rfl⟩ := (R.mem_range_α e j).2 (by
        show R.value ⟨_, j⟩ • _ = _
        rw [hj, mul_smul, mul_smul, inv_smul_smul]
        exact congrArg _ (R.value_smul ⟨_, g⟩))
      refine ⟨c, R.value_injective ((key c).trans ?_)⟩
      rw [show R.value ⟨_, edgeHom (e, true) c⟩ = _ from hj]
      simp [mul_assoc]
  · exact R.mem_range_α e g

/-- The edge of a direction is a translate of the chosen edge. -/
theorem exists_translate (d : Γ'.E × Bool) : ∃ k : G, ∀ g : G,
    s(g • R.vertex (source d), g • R.letter d • R.vertex (target d)) =
      s((g * k) • R.vertex (Γ'.tail d.1), (g * k) • R.γ d.1 • R.vertex (Γ'.head d.1)) := by
  obtain ⟨e, _ | _⟩ := d
  · refine ⟨(R.γ e)⁻¹, fun g => ?_⟩
    rw [Sym2.eq_swap, mul_smul, mul_smul, inv_smul_smul]
    rfl
  · refine ⟨1, fun g => ?_⟩
    rw [mul_one]
    rfl

end Realisation

namespace Iso

variable (φ : Iso Γ Γ') (R : Realisation Γ' T' G X)

/-- The image of an edge with a direction. -/
abbrev dart (d : Γ.E × Bool) : Γ'.E × Bool :=
  (φ.edge d.1, d.2 == φ.isOriented d.1)

theorem source_dart (d : Γ.E × Bool) : source (φ.dart d) = φ.vertex (source d) :=
  (congrArg Sigma.fst (φ.map_edgeHom d 1)).symm

theorem dart_false (e : Γ.E) :
    φ.dart (e, false) = ((φ.dart (e, true)).1, !(φ.dart (e, true)).2) := by
  simp [dart]

theorem source_not (d : Γ'.E × Bool) : source (d.1, !d.2) = target d := by
  obtain ⟨e, _ | _⟩ := d <;> rfl

theorem target_dart (e : Γ.E) : target (φ.dart (e, true)) = φ.vertex (Γ.head e) := by
  rw [← source_not, ← dart_false, source_dart]
  rfl

/-- The element of the group that acts for a conjugating element. -/
def conj (d : Γ.E × Bool) : G :=
  R.value ⟨_, φ.δ d⟩

theorem conj_smul (d : Γ.E × Bool) :
    φ.conj R d • R.vertex (φ.vertex (source d)) = R.vertex (φ.vertex (source d)) := by
  rw [← source_dart]
  exact R.value_smul ⟨_, φ.δ d⟩

theorem value_vertexIso (d : Γ.E × Bool) (c : Γ.edgeGroup d.1) :
    R.value ⟨_, φ.vertexIso _ (edgeHom d c)⟩ =
      φ.conj R d * R.value ⟨_, edgeHom (φ.dart d) (φ.edgeIso d.1 c)⟩ * (φ.conj R d)⁻¹ := by
  rw [φ.map_edgeHom, R.value_mul, R.value_mul, R.value_inv]
  rfl

/-- The element that moves a chosen vertex to the end of a chosen edge. -/
def pullbackγ (e : Γ.E) : G :=
  φ.conj R (e, true) * R.letter (φ.dart (e, true)) * (φ.conj R (e, false))⁻¹

theorem pullbackγ_smul (e : Γ.E) : φ.pullbackγ R e • R.vertex (φ.vertex (Γ.head e)) =
    φ.conj R (e, true) • R.letter (φ.dart (e, true)) • R.vertex (target (φ.dart (e, true))) := by
  rw [pullbackγ, mul_smul, mul_smul, target_dart]
  exact congrArg (_ • _ • ·) (inv_smul_eq_iff.2 (φ.conj_smul R (e, false)).symm)

/-- The chosen edge is a translate of the chosen edge over its image. -/
theorem exists_translate (e : Γ.E) : ∃ k : G, ∀ g : G,
    s(g • R.vertex (φ.vertex (Γ.tail e)), g • φ.pullbackγ R e • R.vertex (φ.vertex (Γ.head e))) =
      s((g * k) • R.vertex (Γ'.tail (φ.edge e)),
        (g * k) • R.γ (φ.edge e) • R.vertex (Γ'.head (φ.edge e))) := by
  obtain ⟨k, hk⟩ := R.exists_translate (φ.dart (e, true))
  refine ⟨φ.conj R (e, true) * k, fun g => ?_⟩
  rw [← mul_assoc, ← hk, pullbackγ_smul, mul_smul, mul_smul, source_dart, φ.conj_smul]
  rfl

theorem value_dart_false (e : Γ.E) (c : Γ'.edgeGroup (φ.edge e)) :
    R.value ⟨_, edgeHom (φ.dart (e, false)) c⟩ = (R.letter (φ.dart (e, true)))⁻¹ *
      R.value ⟨_, edgeHom (φ.dart (e, true)) c⟩ * R.letter (φ.dart (e, true)) := by
  suffices ∀ o : Bool, R.value ⟨_, edgeHom (φ.edge e, false == o) c⟩ =
      (R.letter (φ.edge e, true == o))⁻¹ * R.value ⟨_, edgeHom (φ.edge e, true == o) c⟩ *
        R.letter (φ.edge e, true == o) from this _
  rintro (_ | _)
  exacts [R.value_edgeHom_not (φ.edge e) false c, R.value_edgeHom_not (φ.edge e) true c]

theorem exists_conj (d : Γ.E × Bool) (z : Γ'.vertexGroup (φ.vertex (source d))) :
    ∃ y, (⟨_, z⟩ : Σ v, Γ'.vertexGroup v) = ⟨_, φ.δ d * y * (φ.δ d)⁻¹⟩ := by
  have h : ∀ {v w : Γ'.V} (_ : v = w) (z : Γ'.vertexGroup v), ∃ z' : Γ'.vertexGroup w,
      (⟨v, z⟩ : Σ v, Γ'.vertexGroup v) = ⟨w, z'⟩ := by
    rintro v _ rfl z
    exact ⟨z, rfl⟩
  obtain ⟨z', hz'⟩ := h (φ.source_dart d).symm z
  exact ⟨(φ.δ d)⁻¹ * z' * φ.δ d, by simpa [mul_assoc] using hz'⟩

/-- The group of an edge is the stabilizer of the chosen edge. -/
theorem mem_range_iff (e : Γ.E) (g : Γ.vertexGroup (Γ.tail e)) : g ∈ (Γ.α e).range ↔
    R.value ⟨_, φ.vertexIso _ g⟩ • φ.pullbackγ R e • R.vertex (φ.vertex (Γ.head e)) =
      φ.pullbackγ R e • R.vertex (φ.vertex (Γ.head e)) := by
  obtain ⟨y, hy⟩ := φ.exists_conj (e, true) (φ.vertexIso _ g)
  have hval : R.value ⟨_, φ.vertexIso _ g⟩ =
      φ.conj R (e, true) * R.value ⟨_, y⟩ * (φ.conj R (e, true))⁻¹ := by
    rw [show R.value ⟨_, φ.vertexIso _ g⟩ = _ from congrArg R.value hy, R.value_mul, R.value_mul,
      R.value_inv]
    rfl
  rw [pullbackγ_smul, hval, mul_smul, mul_smul, inv_smul_smul, smul_left_cancel_iff,
    ← R.mem_range_edgeHom]
  constructor
  · rintro ⟨c, rfl⟩
    refine ⟨φ.edgeIso e c, ?_⟩
    have := (φ.map_edgeHom (e, true) c).symm.trans hy
    simpa using this
  · rintro ⟨c, hc⟩
    obtain ⟨c, rfl⟩ := (φ.edgeIso e).surjective c
    refine ⟨c, ?_⟩
    have := (φ.map_edgeHom (e, true) c).trans ((by rw [← hc]) : _ = _) |>.trans hy.symm
    exact (φ.vertexIso _).injective (eq_of_heq (Sigma.mk.inj this).2)

/-- A realisation of a graph of groups gives one of every isomorphic graph of groups. -/
def pullback : Realisation Γ ∅ G X where
  vertex v := R.vertex (φ.vertex v)
  γ := φ.pullbackγ R
  existsUnique_vertex x := φ.vertex.bijective.existsUnique_iff.1 (R.existsUnique_vertex x)
  adj_iff x y := by
    rw [R.adj_iff]
    constructor
    · rintro ⟨e, g, h⟩
      obtain ⟨e, rfl⟩ := φ.edge.surjective e
      obtain ⟨k, hk⟩ := φ.exists_translate R e
      exact ⟨e, g * k⁻¹, by rw [hk, inv_mul_cancel_right, h]⟩
    · rintro ⟨e, g, h⟩
      obtain ⟨k, hk⟩ := φ.exists_translate R e
      exact ⟨φ.edge e, g * k, by rw [← hk, h]⟩
  edge_unique e e' g h := by
    choose k hk using φ.exists_translate R
    have h1 : ∀ e, s(R.vertex (φ.vertex (Γ.tail e)),
        φ.pullbackγ R e • R.vertex (φ.vertex (Γ.head e))) =
        s(k e • R.vertex (Γ'.tail (φ.edge e)),
          k e • R.γ (φ.edge e) • R.vertex (Γ'.head (φ.edge e))) := fun e => by
      simpa using hk e 1
    rw [hk, h1] at h
    obtain ⟨he, h2⟩ := R.edge_unique _ _ ((k e')⁻¹ * (g * k e)) (by
      simpa [mul_smul] using congrArg (Sym2.map ((k e')⁻¹ • ·)) h)
    obtain rfl := φ.edge.injective he
    rw [mul_smul, inv_smul_eq_iff] at h2
    rw [h2] at h
    have h3 := Sym2.congr_right.1 h
    refine ⟨rfl, ?_⟩
    rcases Sym2.eq_iff.1 (h1 e) with ⟨h4, -⟩ | ⟨h4, -⟩
    · rw [h4, ← mul_smul, h2]
    · rw [h4, ← mul_smul, h3]
  γ_eq_one _ h := h.elim
  vertexIso v := (φ.vertexIso v).trans (R.vertexIso (φ.vertex v))
  mem_range_α := φ.mem_range_iff R
  map_ω e c := by
    show R.value ⟨_, φ.vertexIso _ (edgeHom (e, false) c)⟩ = (φ.pullbackγ R e)⁻¹ *
      R.value ⟨_, φ.vertexIso _ (edgeHom (e, true) c)⟩ * φ.pullbackγ R e
    rw [value_vertexIso, value_vertexIso, value_dart_false, pullbackγ]
    simp [mul_assoc]

/-- Isomorphic graphs of groups have isomorphic fundamental groups. -/
theorem nonempty_mulEquiv (φ : Iso Γ Γ') {T : Set Γ.E} (hT : IsMaximalTree Γ.tail Γ.head T)
    (hT' : IsMaximalTree Γ'.tail Γ'.head T') :
    Nonempty (FundamentalGroup Γ T ≃* FundamentalGroup Γ' T') := by
  obtain ⟨R⟩ := (φ.pullback (treeRealisation hT')).nonempty_of_isMaximalTree hT
  exact ⟨MulEquiv.ofBijective R.toHom
    ((R.bijective_toHom_iff hT (tree_connected hT')).2 (tree_isTree hT'))⟩

end Iso

end Published3.BassSerre
