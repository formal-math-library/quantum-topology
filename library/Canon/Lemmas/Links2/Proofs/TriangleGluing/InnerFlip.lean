import Canon.Lemmas.Links2.Proofs.TriangleGluing.FractionField
import Canon.Lemmas.QuantumTeichmuller.CoordinateChangeFamily
import Canon.Other.Proofs.Lemmas.Skein.ChekhovFock.ExchangeRules
import Canon.Other.Proofs.Lemmas.Skein.ChekhovFock.InnerQuantumFlip
import Canon.Other.Proofs.Lemmas.Skein.ChekhovFock.QuantumFlipExchange
import Canon.QuantumTeichmuller.ChekhovFockCoordinateChange

/-!
# The coordinate change of a diagonal exchange on the interior edges

For a diagonal exchange of triangle gluings the proofs describe the coordinate change on the skew
fields of the interior edges by `Canon.TriangleGluing.IsInnerQuantumFlipMap`. Officially an
isomorphism of these skew fields is the coordinate change of two ideal triangulations when it
belongs to the compatible family of all coordinate changes,
`FareySet.IdealTriangulation.IsChekhovFockCoordinateChange`. For a triangulation and its diagonal
exchange the two conditions are the same.

## Main results

* `Published2.Links.TriangleGluing.isFlip_of_isFlip`: the gluings under a diagonal exchange differ
  by a diagonal exchange.
* `Published2.Links.TriangleGluing.isChekhovFockCoordinateChange_iff`: the coordinate changes are
  the same.
-/

noncomputable section

open FareySet FareySet.IdealTriangulation Canon Canon.TriangleGluing

namespace Published2.Links.TriangleGluing

section Flip

variable {E F F₁ F' F₁' : Type*}

/-- A bijection of the sides of two sets of triangles that commutes with rotation comes from a
bijection of the triangles. -/
theorem exists_faceEquiv {side : F → Fin 3 → E} {side₁ : F₁ → Fin 3 → E}
    (ε : F × Fin 3 ≃ F₁ × Fin 3) (hrot : ∀ c, ε (c.1, c.2 + 1) = ((ε c).1, (ε c).2 + 1))
    (hside : ∀ c, side₁ (ε c).1 (ε c).2 = side c.1 c.2) :
    ∃ π : F ≃ F₁, ∀ f, IsRotation (side f) (side₁ (π f)) := by
  have h : ∀ f k, ε (f, k) = ((ε (f, 0)).1, (ε (f, 0)).2 + k) := fun f k => by
    have h1 := hrot (f, 0)
    have h2 := hrot (f, 0 + 1)
    fin_cases k
    · simp
    · simpa using h1
    · simp only [h1] at h2
      simpa [add_assoc] using h2
  have hinj : Function.Injective fun f => (ε (f, 0)).1 := fun f g hfg => by
    have : ε (f, (ε (g, 0)).2 - (ε (f, 0)).2) = ε (g, 0) := by
      rw [h f, add_sub_cancel]
      exact Prod.ext hfg rfl
    exact congrArg Prod.fst (ε.injective this)
  have hsurj : Function.Surjective fun f => (ε (f, 0)).1 := fun f₁ => by
    obtain ⟨⟨f, k⟩, hf⟩ := ε.surjective (f₁, 0)
    exact ⟨f, by rw [h f] at hf; exact congrArg Prod.fst hf⟩
  refine ⟨Equiv.ofBijective _ ⟨hinj, hsurj⟩, fun f => ⟨(ε (f, 0)).2, fun k => ?_⟩⟩
  rw [← hside (f, k), h f, add_comm k]
  rfl

/-- A diagonal exchange depends neither on the names of the triangles nor on the sides from which
they are read. -/
theorem isFlip_congr {G : TriangleGluing E F} {G₁ : TriangleGluing E F₁} {G' : TriangleGluing E F'}
    {G₁' : TriangleGluing E F₁'} {i : E} (π : F ≃ F₁)
    (hπ : ∀ f, IsRotation (G.side f) (G₁.side (π f))) (π' : F' ≃ F₁')
    (hπ' : ∀ f, IsRotation (G'.side f) (G₁'.side (π' f))) (h : G₁.IsFlip G₁' i) :
    G.IsFlip G' i := by
  obtain ⟨j, k, l, m, T₁, T₂, σ, hne, h₁, h₂, h₁', h₂', hf⟩ := h
  have key : ∀ f, IsRotation (G.side (π.symm f)) (G₁.side f) := fun f => by
    simpa using hπ (π.symm f)
  have key' : ∀ f, IsRotation (G'.side (π'.symm f)) (G₁'.side f) := fun f => by
    simpa using hπ' (π'.symm f)
  refine ⟨j, k, l, m, π.symm T₁, π.symm T₂, (π.trans σ).trans π'.symm, π.symm.injective.ne hne,
    (key _).trans h₁, (key _).trans h₂, ?_, ?_, fun f e₁ e₂ => ?_⟩
  · simpa using (key' (σ T₁)).trans h₁'
  · simpa using (key' (σ T₂)).trans h₂'
  · refine (key' (σ (π f))).trans ((hf (π f) ?_ ?_).trans (isRotation_symm (hπ f)))
    · rintro rfl
      simp at e₁
    · rintro rfl
      simp at e₂

/-- An edge with a corner before the diagonal of a square is one of two sides of the square. -/
theorem cornerCount_ne_zero_iff [Finite F] {G : TriangleGluing E F} {i j k l m : E}
    (hsq : G.IsSquare i j k l m) (h : E) : G.cornerCount i h ≠ 0 ↔ k = h ∨ m = h := by
  obtain ⟨T₁, T₂, hne, ⟨d₁, h₁⟩, ⟨d₂, h₂⟩⟩ := hsq
  rw [Canon.TriangleGluing.cornerCount, ← Nat.pos_iff_ne_zero, Set.ncard_pos]
  constructor
  · rintro ⟨⟨f, n⟩, hi, rfl⟩
    have key : ∀ a b : Fin 3, a + 1 = 2 - b → a + b = 1 := by decide
    rcases incidence_of_square hne h₁ h₂ hi with he | he <;> rw [Prod.mk.injEq] at he
    · exact .inl (by rw [he.1, h₁, key _ _ he.2]; rfl)
    · exact .inr (by rw [he.1, h₂, key _ _ he.2]; rfl)
  · rintro (rfl | rfl)
    · refine ⟨(T₁, 1 - d₁), ?_, ?_⟩
      · rw [h₁, show 1 - d₁ + 1 + d₁ = 1 + 1 by abel]; rfl
      · simp [h₁]
    · refine ⟨(T₂, 1 - d₂), ?_, ?_⟩
      · rw [h₂, show 1 - d₂ + 1 + d₂ = 1 + 1 by abel]; rfl
      · simp [h₂]

/-- The edges that are two neighbouring sides of a square are those without a signed number of
corners with the diagonal but with a corner. -/
theorem isFoldedSide_iff [Fintype F] {G : TriangleGluing E F} {i j k l m : E}
    (hsq : G.IsSquare i j k l m) (h : E) :
    G.IsFoldedSide i h ↔ G.skewAdjacency h i = 0 ∧ G.cornerCount i h ≠ 0 := by
  classical
  rw [cornerCount_ne_zero_iff hsq, skewAdjacency_col_of_square hsq]
  obtain ⟨t₁, t₂, t₃, t₄⟩ := not_three_sides_of_square hsq
  constructor
  · rintro ⟨k', l', hs | hs⟩ <;>
      rcases isSquare_unique hsq hs with ⟨a, b, c, d⟩ | ⟨a, b, c, d⟩ <;> grind
  · rintro ⟨h0, h1⟩
    have h2 : j = h ∨ l = h := by grind
    rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl
    exacts [⟨l, m, .inl hsq⟩, ⟨m, j, .inr hsq.rotate⟩, ⟨k, l, .inr hsq⟩, ⟨j, k, .inl hsq.rotate⟩]

end Flip

section Farey

variable {C Γ ι F F' : Type*} [Group Γ] [CircularOrder C] [MulAction Γ C] {S E : Type*}
  [TopologicalSpace S] [TopologicalSpace E] [MulAction Γ E] [SimplyConnectedSpace E] {p : E → S}
  {cusp : C → Filter E} {T T' : FareySet.IdealTriangulation Γ p cusp ι} {G : TriangleGluing ι F}
  {G' : TriangleGluing ι F'}

/-- The triangle gluings under an official ideal triangulation and its diagonal exchange differ by
the diagonal exchange in the same edge. -/
theorem isFlip_of_isFlip (h : LiesOver Γ T.label G.side) (h' : LiesOver Γ T'.label G'.side) {i : ι}
    (hf : T.IsFlip T' i) : G.IsFlip G' i := by
  obtain ⟨n, T₀, π, h1, h2, h3, h4, -⟩ := T.exists_surface
  obtain ⟨T₀', π', f₁, f₂, k₁, k₂, hne, hi, hex, c1, c2, c3, c4⟩ :=
    hf.exists_corner_map T₀ π h1 h2 h3 h4
  obtain ⟨ε, hrot, hε⟩ := h.exists_sideEquiv (side' := T₀.side) ⟨π, h1, h2, h3, h4⟩
  obtain ⟨ε', hrot', hε'⟩ := h'.exists_sideEquiv (side' := T₀'.side) ⟨π', c1, c2, c3, c4⟩
  obtain ⟨ρ, hρ⟩ := exists_faceEquiv ε hrot hε
  obtain ⟨ρ', hρ'⟩ := exists_faceEquiv ε' hrot' hε'
  refine isFlip_congr (G₁ := ofSurface T₀) (G₁' := ofSurface T₀') ρ hρ ρ' hρ'
    (isFlip_iff.2 ⟨f₁, k₁, f₂, k₂, Equiv.refl _, hne, hi, hex.2.1.symm.trans hi, fun f =>
      ⟨0, fun n => ?_⟩⟩)
  rw [add_zero]
  exact congrFun (congrFun hex.2.2.1 f) n

variable {R : Type*} [CommRing R] [IsDomain R] [Fintype ι] [DecidableEq ι] [Fintype F]
  (h : LiesOver Γ T.label G.side) (h' : LiesOver Γ T'.label G'.side) {q : Rˣ}

omit [Fintype F] in
/-- An isomorphism of the official skew fields on the inner edges, on the generator of an interior
edge of the gluing. -/
theorem conj_innerFractionGen (φ : T'.InnerFractionAlgebra R (q ^ 2) ≃ₐ[R]
    T.InnerFractionAlgebra R (q ^ 2)) (a : G'.interiorEdges) (ha : T'.IsInnerEdge a) :
    (((innerFractionEquiv h' q).symm.trans φ).trans (innerFractionEquiv h q)).toAlgHom
        (G'.innerFractionGen q a) =
      innerFractionEquiv h q (φ (T'.innerFractionGen (q ^ 2) a ha)) := by
  have h1 := innerFractionEquiv_innerFractionGen h' q a ha
  rw [show innerEdgeEquiv h' ⟨a, ha⟩ = a from Subtype.ext rfl] at h1
  exact congrArg (fun y => innerFractionEquiv h q (φ y)) ((AlgEquiv.symm_apply_eq _).2 h1.symm)

/-- The official coordinate change of a diagonal exchange obeys the rule of the proofs. -/
theorem isInnerQuantumFlipMap_of_isChekhovFockCoordinateChange {i : ι} (hf : T.IsFlip T' i)
    {φ : T'.InnerFractionAlgebra R (q ^ 2) ≃ₐ[R] T.InnerFractionAlgebra R (q ^ 2)}
    (hφ : IsChekhovFockCoordinateChange (q ^ 2) T T' φ) :
    IsInnerQuantumFlipMap G G' q (Equiv.refl ι) i
      (((innerFractionEquiv h' q).symm.trans φ).trans (innerFractionEquiv h q)).toAlgHom := by
  obtain ⟨Θ, hΘ, rfl⟩ := hφ
  have := T.isFareyAction
  have hG := isFlip_of_isFlip h h' hf
  have hi := hf.isInnerEdge
  have hi' := hf.symm.isInnerEdge
  obtain ⟨j, k, l, m, T₁, T₂, -, hne, r₁, r₂, -⟩ := id hG
  have hsq : G.IsSquare i j k l m := ⟨T₁, T₂, hne, r₁, r₂⟩
  have hgen : ∀ (c : G.interiorEdges) (hc : T.IsInnerEdge c),
      innerFractionEquiv h q (T.innerFractionGen (q ^ 2) c hc) = G.innerFractionGen q c :=
    fun c hc => (innerFractionEquiv_innerFractionGen h q c hc).trans
      (congrArg _ (Subtype.ext rfl))
  obtain ⟨f1, f2⟩ := hΘ.2.2.2 T T' i hi hi' hf
  have hadj := skewAdjacency_eq h
  refine ⟨hG, fun a c ha hc => ?_, fun a b c ha hc hb => ?_, fun a b c ha hc hne hb => ?_⟩
  · obtain ⟨a, ha'⟩ := a
    obtain ⟨c, hc'⟩ := c
    change a = i at ha
    change c = i at hc
    subst ha hc
    rw [conj_innerFractionGen h h' _ _ hi', f1, map_inv₀, hgen ⟨_, hc'⟩]
  · obtain ⟨a, ha'⟩ := a
    obtain ⟨b, hb'⟩ := b
    obtain ⟨c, hc'⟩ := c
    change a = b at ha
    change c = i at hc
    subst ha hc
    have hbi : a ≠ c := by
      rintro rfl
      obtain ⟨k', l', hs | hs⟩ := hb
      exacts [(side_ne_of_square hs).1 rfl, (side_ne_of_square hs).1 rfl]
    have hh : T.IsInnerEdge a := ((innerEdgeEquiv h).symm ⟨a, hb'⟩).2
    have hh' : T'.IsInnerEdge a := ((innerEdgeEquiv h').symm ⟨a, ha'⟩).2
    obtain ⟨h0, h1⟩ := (isFoldedSide_iff hsq a).1 hb
    rw [hadj] at h0
    rw [liesOver_cornerCount_eq h] at h1
    rw [conj_innerFractionGen h h' _ _ hh', (f2 a hh hh' hbi).2.2.2 h0 h1, map_mul,
      hgen ⟨_, hc'⟩, hgen ⟨_, hb'⟩]
  · obtain ⟨a, ha'⟩ := a
    obtain ⟨b, hb'⟩ := b
    obtain ⟨c, hc'⟩ := c
    change a = b at ha
    change c = i at hc
    subst ha hc
    have hh : T.IsInnerEdge a := ((innerEdgeEquiv h).symm ⟨a, hb'⟩).2
    have hh' : T'.IsInnerEdge a := ((innerEdgeEquiv h').symm ⟨a, ha'⟩).2
    have key : Θ T T' (T'.innerFractionGen (q ^ 2) a hh') =
        quantumFlipFactor (q ^ 2) (G.skewAdjacency a c) (T.innerFractionGen (q ^ 2) c hi) *
          T.innerFractionGen (q ^ 2) a hh := by
      obtain ⟨g1, g2, g3, -⟩ := f2 a hh hh' hne
      rw [hadj]
      rcases lt_trichotomy 0 (T.adjacency a c) with h0 | h0 | h0
      · rw [g1 h0, quantumFlipFactor, if_pos h0.le, xMutationProd]
        congr 4
        omega
      · rw [← h0, quantumFlipFactor_zero, one_mul]
        refine g3 h0.symm (not_ne_iff.1 fun h1 => hb ((isFoldedSide_iff hsq a).2 ⟨?_, ?_⟩))
        · rw [hadj, ← h0]
        · rwa [liesOver_cornerCount_eq h]
      · rw [g2 h0, quantumFlipFactor, if_neg (not_le.2 h0), xMutationProd]
        congr 5
        omega
    rw [conj_innerFractionGen h h' _ _ hh', key, map_mul, hgen ⟨_, hb'⟩, ← hgen ⟨_, hc'⟩ hi]
    congr 1
    exact map_quantumFlipFactor (innerFractionEquiv h q).toAlgHom _ _ _

/-- **The coordinate changes agree**: let `T'` be the diagonal exchange of the official ideal
triangulation `T` in the edge `i`, and let `G'` and `G` be the triangle gluings under them. Then an
isomorphism of the skew fields on the inner edges is the official coordinate change, for the square
of the parameter, exactly when it obeys the rule of the proofs for the exchange of `i`. -/
theorem isChekhovFockCoordinateChange_iff {i : ι} (hf : T.IsFlip T' i)
    (φ : T'.InnerFractionAlgebra R (q ^ 2) ≃ₐ[R] T.InnerFractionAlgebra R (q ^ 2)) :
    IsChekhovFockCoordinateChange (q ^ 2) T T' φ ↔ IsInnerQuantumFlipMap G G' q (Equiv.refl ι) i
      (((innerFractionEquiv h' q).symm.trans φ).trans (innerFractionEquiv h q)).toAlgHom := by
  refine ⟨isInnerQuantumFlipMap_of_isChekhovFockCoordinateChange h h' hf, fun hφ => ?_⟩
  obtain ⟨Θ, hΘ⟩ := exists_isCoordinateChange Γ p cusp ι R (q ^ 2)
  refine ⟨Θ, hΘ, ?_⟩
  have hψ := isInnerQuantumFlipMap_of_isChekhovFockCoordinateChange h h' hf ⟨Θ, hΘ, rfl⟩
  have := T.isFareyAction
  have key : (((innerFractionEquiv h' q).symm.trans (Θ T T')).trans
      (innerFractionEquiv h q)).toAlgHom =
      (((innerFractionEquiv h' q).symm.trans φ).trans (innerFractionEquiv h q)).toAlgHom := by
    refine BasedQuantumTorus.fractionAlgHom_ext_gen fun a => ?_
    let c : G.interiorEdges := innerEdgeEquiv h ⟨i, hf.isInnerEdge⟩
    let b : G.interiorEdges :=
      innerEdgeEquiv h ⟨a, (hf.isInnerEdge_iff a).2 ((innerEdgeEquiv h').symm a).2⟩
    by_cases hai : (a : ι) = i
    · exact (hψ.map_diagonal a c hai rfl).trans (hφ.map_diagonal a c hai rfl).symm
    · by_cases hb : G.IsFoldedSide i a
      · exact (hψ.map_folded a b c rfl rfl hb).trans (hφ.map_folded a b c rfl rfl hb).symm
      · exact (hψ.map_of_ne a b c rfl rfl hai hb).trans (hφ.map_of_ne a b c rfl rfl hai hb).symm
  refine AlgEquiv.ext fun x => (innerFractionEquiv h q).injective ?_
  simpa using DFunLike.congr_fun key (innerFractionEquiv h' q x)

end Farey

end Published2.Links.TriangleGluing
