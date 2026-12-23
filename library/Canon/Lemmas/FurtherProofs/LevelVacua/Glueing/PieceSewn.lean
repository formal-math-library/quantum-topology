/-
Sewing on a part of a surface which is glued.
-/
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Glueing.PiecePlumbed
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Glueing.PieceSewn
import Canon.Lemmas.FurtherProofs.LevelVacua.Morphisms.Pushforward
import Canon.Lemmas.FurtherProofs.LevelVacua.Sewing

/-!
# Sewing on parts of marked surfaces

Let glueing data of a marked surface restrict to glueing data of a part.  Forms on the surfaces
which are forms of the part times one factor read off the rest are sewn as soon as the forms of the
part are, with the same factor of sewing.  The rest of a plumbed curve is the rest of the curve it
is plumbed from.

## Main results

* IsPieceGlueing.label_map `LevelVacua.IsPieceGlueing`: the labels of the part.
* IsPieceGlueing.isSewnAt_of_mul `LevelVacua.IsPieceGlueing`: products of sewn forms are sewn.
-/

open Set Filter Function Topology Metric BordismB BordismB.MarkedSurface CFT
open ModularFunctor (LabelSet)
open scoped Manifold ContDiff TensorProduct

noncomputable section

open FarTopology.ConformalBlocks

namespace LevelVacua

variable {D : LevelData} {A W : MarkedSurface} {k n : ℕ}

/-- The weights at the indices of a part. -/
theorem pointWeight_map {e : A.points → W.points} {l : W.points → D.Label} {l₁ : A.points → D.Label}
    (hl : ∀ a, l (e a) = l₁ a) (j : Fin k → Fin n) (i : PointIndex A k) :
    pointWeight D l (i.map e j) = pointWeight D l₁ i := by
  rcases i with a | a
  · exact hl a
  · rfl

variable {A' W' : MarkedSurface} {ι : A.surface.carrier → W.surface.carrier}
  {e : A.points → W.points} {p q : A.points}
  {g : Module.RaySpace (TangentSpace (𝓡 2) (p : A.surface.carrier)) →
    Module.RaySpace (TangentSpace (𝓡 2) (q : A.surface.carrier))}
  {g' : Module.RaySpace (TangentSpace (𝓡 2) (e p : W.surface.carrier)) →
    Module.RaySpace (TangentSpace (𝓡 2) (e q : W.surface.carrier))}
  {ι' : A'.surface.carrier → W'.surface.carrier} {e' : A'.points → W'.points}
  {c : PointedCurve W n} {j : Fin k ↪ Fin n}

namespace IsPieceGlueing

variable {hι : IsPiece ι e} {hι' : IsPiece ι' e'} {G : A.Glueing p q g A'}
  {G₂ : W.Glueing (e p) (e q) g' W'}

/-- **The labels of the part** are those of the glueing of the part. -/
theorem label_map (h : IsPieceGlueing hι hι' G G₂) {l : W'.points → D.Label}
    {l₁ : A'.points → D.Label} (hl : ∀ y, l (e' y) = l₁ y) (μ : D.Label) (x : A.points) :
    G₂.label l μ (e x) = G.label l₁ μ x := by
  rcases eq_or_ne x p with rfl | hxp
  · rw [G₂.label_left, G.label_left]
  rcases eq_or_ne x q with rfl | hxq
  · rw [G₂.label_right, G.label_right]
  have hx : (x : A.surface.carrier) ∈ ({(p : A.surface.carrier), (q : A.surface.carrier)}ᶜ :
      Set A.surface.carrier) := fun hpq => hpq.elim
    (fun he => hxp (Subtype.ext he)) fun he => hxq (Subtype.ext he)
  obtain ⟨y, hy, hyx⟩ := G.bijOn_collapse.surjOn hx
  have hy' : y ∈ A'.points := (G.mem_points_iff y).2 ⟨hy, hyx ▸ x.2⟩
  rw [G₂.label_collapse l μ (e' ⟨y, hy'⟩) (e x) (h.collapse_point hyx),
    G.label_collapse l₁ μ ⟨y, hy'⟩ x hyx, hl]

/-- **Sewing passes from the part to the surface.**  The forms on the surfaces are sewn when, at
each plumbed curve, they are the forms of the part at the restrictions times one factor, for all
tensors which agree off the part. -/
theorem isSewnAt_of_mul (h : IsPieceGlueing hι hι' G G₂) {γ : SewingFamily D} {f : ℂ → ℂ} {t : ℝ}
    {l : W'.points → D.Label} {l₁ : A'.points → D.Label} (hl : ∀ y, l (e' y) = l₁ y)
    (hj : ∀ i, c.point (Sum.inr i) ∈ range ι ↔ i ∈ range j) {Φ₁ : FormFamily D l₁}
    {Ψ₁ : ∀ μ, FormFamily D (G.label l₁ μ)}
    (H : IsSewnAt G γ f t l₁ (hι.restrictCurve c j hj) Φ₁ Ψ₁) {Φ : FormFamily D l}
    {Ψ : ∀ μ, FormFamily D (G₂.label l μ)}
    (hmul : ∀ c'' (hc : PointedCurve.IsPlumbed G₂ c t c'') (u' : ∀ i, D.module
      (pointWeight D l i)), ∃ r : ℂ,
      Φ n c'' (PiTensorProduct.tprod ℂ u') =
          Φ₁ k (hι'.restrictCurve c'' j (h.point_mem_range_iff hc hj))
            (PiTensorProduct.tprod ℂ fun i => moduleCast D
              (pointWeight_map (fun y => (hl y)) j i)
              (u' (i.map e' j))) * r ∧
        ∀ μ (w : ∀ i, D.module (pointWeight D (G₂.label l μ) i)),
          (∀ (y : W'.points) (x : W.points) (hx : G₂.collapse y = x), x ∉ range e →
            moduleCast D (w' := pointWeight (m := n) D l (Sum.inl y))
              (G₂.label_collapse l μ y x hx) (w (Sum.inl x)) =
                u' (Sum.inl y)) →
          (∀ i ∉ range j, w (Sum.inr i) = u' (Sum.inr i)) →
            Ψ μ n c (PiTensorProduct.tprod ℂ w) =
              Ψ₁ μ k (hι.restrictCurve c j hj) (PiTensorProduct.tprod ℂ fun i => moduleCast D
                (pointWeight_map (fun x => (IsPieceGlueing.label_map h hl μ x)) j i)
                (w (i.map e j))) * r) : IsSewnAt G₂ γ f t l c Φ Ψ := by
  intro c'' hc u' u hu hk
  obtain ⟨r, hΦ, hΨ⟩ := hmul c'' hc u'
  have hcast : ∀ μ i, pointWeight D (G₂.label l μ) (i.map e j) =
      pointWeight D (G.label l₁ μ) i := fun μ =>
    pointWeight_map (fun x => (IsPieceGlueing.label_map h hl μ x)) j
  rw [hΦ]
  refine ((H _ (h.isPlumbed_restrictCurve hc hj) _
    (fun μ i => moduleCast D (hcast μ i) (u μ (i.map e j)))
    (fun μ y x hx => ?_) fun μ i => ?_).mul_right r).congr_fun fun a => ?_
  · exact ((moduleCast_trans _ _ _).trans (moduleCast_trans _ _ _).symm).trans
      (congrArg (moduleCast D _) (hu μ (e' y) (e x) (h.collapse_point hx)))
  · exact congrArg (moduleCast D rfl) (hk μ (j i))
  · simp only [sewnTerm, mul_assoc]
    refine congrArg (sewingCoefficient f a.1 t a.2 * ·) ?_
    let := Classical.decEq (PointIndex W n)
    let := Classical.decEq (PointIndex A k)
    let e₀ : PointIndex A k ↪ PointIndex W n :=
      ⟨fun i => i.map e j, hι.injective_points.sumMap j.injective⟩
    refine (apply_insertPair_eq_mul e₀ (fun i => moduleCast D (hcast a.1 i))
      (i := Sum.inl p) (j := Sum.inl q)
      (fun he => G.isGlueingMap.1 (Sum.inl_injective he)) (Ψ a.1 n c)
      (Ψ₁ a.1 k (hι.restrictCurve c j hj)) r (u a.1) (fun w hw => ?_) _).trans ?_
    · refine hΨ a.1 w (fun y x hx hxe => ?_) fun i hi => ?_
      · refine (congrArg (moduleCast D _) (hw (Sum.inl x) ?_)).trans (hu a.1 y x hx)
        rintro ⟨x' | l', he⟩
        · exact hxe ⟨x', Sum.inl_injective he⟩
        · exact Sum.inr_ne_inl he
      · refine (hw (Sum.inr i) ?_).trans (hk a.1 i)
        rintro ⟨x' | l', he⟩
        · exact Sum.inl_ne_inr he
        · exact hi ⟨l', Sum.inr_injective he⟩
    · refine congrArg (fun z => Ψ₁ a.1 k _ z * r) (congrArg (insertPair _ _) ?_)
      refine (TensorProduct.map_map _ _ _ _ _).trans
        (congrArg (fun F : _ →ₗ[ℂ] _ => F (γ a.1 a.2)) (congrArg₂ TensorProduct.map
          (LinearMap.ext fun x => moduleCast_trans _ _ x)
          (LinearMap.ext fun x => moduleCast_trans _ _ x)))

end IsPieceGlueing

end LevelVacua

end
