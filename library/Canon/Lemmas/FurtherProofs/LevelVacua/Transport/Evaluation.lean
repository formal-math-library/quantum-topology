/-
Evaluation at a pointed curve identifies the covariantly constant sections with its vacua.
-/
import Canon.Lemmas.FurtherProofs.LevelVacua.Connection.Propagation
import Canon.Lemmas.FurtherProofs.LevelVacua.PointedPropagation
import Canon.Lemmas.FurtherProofs.LevelVacua.Transport.Compatible
import Canon.Lemmas.FurtherProofs.LevelVacua.Transport.FlatFamily
import Canon.Lemmas.FurtherProofs.LevelVacua.Transport.LocalExtension
import Canon.Lemmas.FurtherProofs.LevelVacua.Transport.Parallel
import Canon.Lemmas.FurtherProofs.LevelVacua.Union.Equiv
import Canon.Lemmas.FurtherProofs.LevelVacua.Union.Section

/-!
# Evaluation of covariantly constant sections

A vacuum at one pointed curve is the value of one and only one covariantly constant section, as
parallel transport of vacua exists, is unique and is flat over squares.  At another curve the
section has the value of the flat family carried to the frame of that curve; it is covariantly
constant along every smooth path, as near each time the path extends by further points fixed
there, which make the paths of based curves.

## Main results

* `LevelVacua.bijective_vacuumValue`: evaluation is bijective.
-/

open BordismB CFT Set Filter Topology Function FarTopology.ConformalBlocks
open scoped Manifold ContDiff

noncomputable section

namespace LevelVacua

open PointedCurve (Frame IsBasedAt IsSmoothPath IsSmoothFamily IsSubframe)

variable {D : LevelData} {S : MarkedSurface} {l : S.points → D.Label}
  {m : ℕ}

/-- A section gives a flat family at every frame. -/
theorem isFlatFamily_section (Φ : flatSections D l) (F : Frame S m) :
    IsFlatFamily F fun b => Φ.1 m b :=
  ⟨fun b _ => Φ.2.1 m b, fun _ _ _ h => (isPropagation_sectionForm h Φ).eq_of_refl,
    fun γ hγ _ => Φ.2.2.2 m γ hγ⟩

/-- A section gives carried families. -/
theorem isCarried_section (Φ : flatSections D l) (F₀ : Frame S m) {n : ℕ} (F : Frame S n) :
    IsCarried F₀ (fun b => Φ.1 m b) F fun b => Φ.1 n b := by
  obtain ⟨n₁, F₁, hF₁⟩ := exists_frame_disjoint F₀ F
  have key : ∀ {k : ℕ} (G : Frame S k),
      (∀ a b, F₁.point (Sum.inr a) ≠ G.point (Sum.inr b)) →
        AreCompatible F₁ (fun b => Φ.1 n₁ b) G fun b => Φ.1 k b := fun G hne => by
    obtain ⟨U, h₁, h₂⟩ := PointedCurve.exists_union F₁ G hne
    exact ⟨U, _, h₁, h₂, isFlatFamily_section Φ U, fun b e _ h => Φ.2.2.1 _ _ _ b e h,
      fun b e _ h => Φ.2.2.1 _ _ _ b e h⟩
  exact ⟨n₁, F₁, _, isFlatFamily_section Φ F₁,
    key F₀ fun a b h => hF₁ a (Or.inl ⟨_, h.symm⟩),
    key F fun a b h => hF₁ a (Or.inr ⟨_, h.symm⟩)⟩

namespace HasParallelTransport

/-- A section is determined by its value at one curve. -/
theorem injective_vacuumValue (hP : HasParallelTransport D l) (c : PointedCurve S m) :
    Injective (vacuumValue D l c) := by
  intro Φ Φ' h
  refine Subtype.ext (funext fun n => funext fun c' => ?_)
  obtain ⟨F₀, hF₀⟩ := c.exists_isBasedAt
  obtain ⟨F, hF⟩ := c'.exists_isBasedAt
  obtain ⟨n₁, F₁, ψ₁, hψ₁, h₁, h₂⟩ := isCarried_section Φ' F₀ F
  have heq : ∀ b, b.IsBasedAt F₀ → Φ'.1 m b = Φ.1 m b := fun b hb =>
    (isFlatFamily_section Φ' F₀).eq_of_apply hP (isFlatFamily_section Φ F₀) hF₀
      (congrArg Subtype.val h.symm) hb
  exact (isCarried_section Φ F₀ F).eq hP ⟨n₁, F₁, ψ₁, hψ₁, h₁.congr_right heq, h₂⟩ hF

/-- Every vacuum is the value of a section. -/
theorem surjective_vacuumValue (hP : HasParallelTransport D l) (c₀ : PointedCurve S m) :
    Surjective (vacuumValue D l c₀) := by
  rintro ⟨v, hv⟩
  obtain ⟨F₀, hF₀⟩ := c₀.exists_isBasedAt
  obtain ⟨ψ₀, hψ₀, hψ₀v⟩ := IsFlatFamily.exists_through hP hF₀ hv
  choose ψ hψ hψc using fun (n : ℕ) (F : Frame S n) => exists_isCarried hP hψ₀ F
  choose Fr hFr using fun (n : ℕ) (c : PointedCurve S n) => c.exists_isBasedAt
  let Φ : FormFamily D l := fun n c => ψ n (Fr n c) c
  have hframe : ∀ {n : ℕ} (F : Frame S n) {c : PointedCurve S n}, c.IsBasedAt F →
      ψ n F c = Φ n c := fun {n} F {c} hc =>
    (IsCarried.isRestriction hP hψ₀
      (PointedCurve.isSubframe_of_isExtension hc (hFr n c) (IsExtension.refl c)) (hψc n F)
      (hψc n (Fr n c)) c c (hFr n c) (IsExtension.refl c)).eq_of_refl
  have hprop : ∀ (k k' : ℕ) (j : Fin k ↪ Fin k') (c : PointedCurve S k)
      (c' : PointedCurve S k'), IsExtension j c c' → IsPropagation D j l (Φ k c) (Φ k' c') :=
    fun k k' j c c' h => IsCarried.isRestriction hP hψ₀
      (PointedCurve.isSubframe_of_isExtension (hFr k c) (hFr k' c') h) (hψc k _) (hψc k' _)
      c c' (hFr k' c') h
  have hvac : ∀ n c, Φ n c ∈ vacua D c l := fun n c => (hψ n _).mem_vacua c (hFr n c)
  refine ⟨⟨Φ, hvac, hprop, fun k c hc t₀ V ℓ σ hV hσ u => ?_⟩, Subtype.ext ?_⟩
  · obtain ⟨n, F, hF⟩ := PointedCurve.exists_frame_avoiding (finite_range (c t₀).point)
    obtain ⟨r, e, hr, hre, he, hex⟩ := hc.exists_normalised_extension t₀
      ⟨fun i => F.point (Sum.inr i), fun a b h => Sum.inr.inj (F.point.injective h)⟩ hF
      (v := fun i => F.dir (Sum.inr i)) fun i => F.dir_ne_zero _
    have hx : ∀ t x, ∃ i : PointIndex S n, (e t).point (i.map id (Fin.natAddEmb k)) ∈
        connectedComponent (α := S.surface.carrier) x := fun t x => by
      obtain ⟨i, hi⟩ := F.exists_point_mem x
      refine ⟨i, ?_⟩
      rcases i with p | a
      · show (e t).point (Sum.inl p) ∈ _
        rwa [show (e t).point (Sum.inl p) = F.point (Sum.inl p) from
          ((e t).point_inl p).trans (F.point_inl p).symm]
      · show (e t).point (Sum.inr (Fin.natAdd k a)) ∈ _
        rw [((hex t).2.2 a).1]
        exact hi
    set b : ℝ → PointedCurve S n := fun t => (e t).keepPoints _ (hx t)
    have hbe : ∀ t, IsExtension (Fin.natAddEmb k) (b t) (e t) := fun t =>
      (e t).isExtension_keepPoints _ (hx t)
    have hb : IsSmoothPath b := he.of_isExtension hx
    have hbF : ∀ t, (b t).IsBasedAt F := fun t =>
      PointedCurve.isBasedAt_of_inr (fun a => ((hex t).2.2 a).1) fun a => ((hex t).2.2 a).2
    have hΦb : IsHorizontal D b l fun t => Φ n (b t) := by
      rw [← funext fun t => hframe F (hbF t)]
      exact (hψ n F).isHorizontal b hb hbF
    have hconn : ∀ {k' : ℕ} (d : PointedCurve S k') (a : Fin k'), ∃ s,
        letI := d.complexStructure.chartedSpace
        IsProjectiveConnectionSeries S.surface S.lagrangian (d.point (Sum.inr a))
          (d.insertion.coord (Sum.inr a)) s := fun d a =>
      exists_isProjectiveConnectionSeries d.complexStructure S.isIntegralLagrangian
        (d.insertion.2 (Sum.inr a)).1 (d.insertion.2 (Sum.inr a)).2.1
        (d.insertion.2 (Sum.inr a)).2.2
    obtain ⟨Ξ, hΞ₀, hΞ, hΞh⟩ := hP.exists_horizontal he t₀ _ (hvac _ (e t₀))
    choose φ hφ hφp using fun t => exists_isPropagation_left (hbe t) (hΞ t)
    have hφh : IsHorizontal D b l φ :=
      hΞh.of_isPropagation hb he hbe (fun t a _ => hconn (e t) a) hφp
    have hφΦ : ∀ t, Φ n (b t) = φ t := hP.eq_of_horizontal hb (fun t => hvac n (b t)) hΦb hφ hφh
      (t₀ := t₀) ((hΞ₀ ▸ hprop _ _ _ _ _ (hbe t₀)).eq_left (hφp t₀))
    have hΞΦ : Ξ = fun t => Φ (k + n) (e t) := funext fun t =>
      IsPropagation.eq_right (hbe t) (hΞ t) (hvac _ (e t)) (hφΦ t ▸ hφp t) (hprop _ _ _ _ _ (hbe t))
    rw [hΞΦ] at hΞh
    have hcr : IsSmoothPath fun t => c (r t) := IsSmoothFamily.isSmoothPath_comp hc hr
    exact IsHorizontal.hasDerivAt_of_eventuallyEq (Φ := Φ k) (c' := fun t => c (r t))
      (hΞh.of_isPropagation hcr he (fun t => (hex t).2.1) (fun t a _ => hconn (e t) a)
        fun t => hprop _ _ _ _ _ (hex t).2.1)
      (hre.mono fun t ht => congrArg c ht) hV hσ u
  · show Φ m c₀ = v
    rw [← hframe F₀ hF₀, ← hψ₀v]
    exact (hψc m F₀).eq hP (IsCarried.self hP hψ₀) hF₀

end HasParallelTransport

/-- **Evaluation at a pointed curve is bijective**: every vacuum of the curve is the value of one
and only one covariantly constant section. -/
theorem bijective_vacuumValue (D : LevelData) (l : S.points → D.Label) (c : PointedCurve S m) :
    Bijective (vacuumValue D l c) :=
  ⟨(hasParallelTransport D l).injective_vacuumValue c,
    (hasParallelTransport D l).surjective_vacuumValue c⟩

end LevelVacua

end
