/-
Closed isotopies of the plane.
-/
import Canon.Lemmas.FurtherTheorems.TangleCobordism.ClosedFamilies.Family
import Canon.Lemmas.FurtherTheorems.TangleCobordism.ClosedFamilies.Moved
import Canon.Lemmas.FurtherTheorems.TangleCobordism.Exterior.Diagram

/-!
# Closed isotopies

An isotopy of the plane that moves the diagram of a tangle, closed outside the box, is one of links.
Where a tangle rests, so does the closed tangle.

## Main definitions

* `FurtherTheorems.TangleCobordism.planeMap`: a diffeomorphism of the plane, in the coordinates of
  diagrams of links.
* `FurtherTheorems.TangleCobordism.IsMovedBy`: a link cobordism moves a diagram by a map of the plane.

## Main results

* `FurtherTheorems.TangleCobordism.exists_isMovedBy`: isotopies of the plane.
* `FurtherTheorems.TangleCobordism.isMovedBy_id`: rests.
-/

open Set Diagram
open scoped Manifold ContDiff Topology

namespace FurtherTheorems.TangleCobordism

open TangleB (proj planeEquiv)
open FurtherTheorems.TangleMovie (longCarrier)

/-- A diffeomorphism of the plane of the box, in the coordinates of the diagrams of links. -/
noncomputable def planeMap (g : (ℝ × ℝ) ≃ₘ⟮𝓘(ℝ, ℝ × ℝ), 𝓘(ℝ, ℝ × ℝ)⟯ (ℝ × ℝ)) :
    EuclideanSpace ℝ (Fin 2) ≃ₘ⟮𝓘(ℝ, EuclideanSpace ℝ (Fin 2)),
      𝓘(ℝ, EuclideanSpace ℝ (Fin 2))⟯ EuclideanSpace ℝ (Fin 2) :=
  planeEquiv.symm.toDiffeomorph.trans (g.trans planeEquiv.toDiffeomorph)

@[simp] theorem planeMap_planeEquiv (g : (ℝ × ℝ) ≃ₘ⟮𝓘(ℝ, ℝ × ℝ), 𝓘(ℝ, ℝ × ℝ)⟯ (ℝ × ℝ))
    (p : ℝ × ℝ) : planeMap g (planeEquiv p) = planeEquiv (g p) :=
  congrArg (fun p => planeEquiv (g p)) (planeEquiv.symm_apply_apply p)

section Links

variable {X Y : Σ P : PD, P.Orientation}

/-- The cobordism `E` is the trace of a family of links whose double points keep their parameters,
and this family moves the diagram of `F` by the map `H` of the plane to that of `G`. -/
def IsMovedBy (F : Knot.Frame X) (G : Knot.Frame Y) (E : Knot.LinkCobordism F.link G.link)
    (H : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) : Prop :=
  ∃ (Φ : ℝ → Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) F.n)
    (e : Fin F.n ≃ Fin G.n) (ψ : Fin F.n → ℝ → ℝ), IsParallel F G Φ e ψ ∧
    (∀ t ∈ Icc (0 : ℝ) 1, ∀ x, (x, t) ∈ E.carrier ↔ x ∈ (Φ t).carrier) ∧
    (∀ t ∈ Icc (0 : ℝ) 1, ∃ D : PlaneDiagram F.n, D.IsProjectionOf (Φ t)) ∧
    ∀ i s, vertProj (Φ 1 i s) = H (F.diagram i s)

end Links

variable {k l k' l' k₀ l₀ : ℕ} {T₀ : TangleB k₀ l₀} {a b : Fin k ≃ Fin k₀}

/-- When the diagram of a tangle is moved inside the rectangle, so is that of the closed tangle. -/
theorem vertProj_closeLink_of_moved {T T' : TangleB k l} (h₀ : HasRays T₀) (h : HasRays T)
    (h' : HasRays T') (hab : EndsAgree T₀ T a b) (hab' : EndsAgree T₀ T' a b)
    {g : (ℝ × ℝ) ≃ₘ⟮𝓘(ℝ, ℝ × ℝ), 𝓘(ℝ, ℝ × ℝ)⟯ (ℝ × ℝ)}
    (hg : ∀ p ∉ Ioo 0 T₀.width ×ˢ Ioo 0 T₀.height, g p = p)
    (hT : ∀ i s, proj (T'.curve i s) = g (proj (T.curve i s)))
    (i : Fin (numCyc (closePerm l l₀ a b))) (s : ℝ) :
    vertProj (closeLink h₀ h' hab' i s) = planeMap g (vertProj (closeLink h₀ h hab i s)) := by
  obtain ⟨j, u, hu, -, h1⟩ := exists_par_eq (V := EuclideanSpace ℝ (Fin 3)) (closePerm l l₀ a b) i s
  have h2 : closeLink h₀ h hab i s = closePiece T₀ T j u := h1 (closePiece T₀ T)
  have h3 : closeLink h₀ h' hab' i s = closePiece T₀ T' j u := h1 (closePiece T₀ T')
  rw [h2, h3, vertProj_closePiece, vertProj_closePiece, planeMap_planeEquiv]
  refine congrArg planeEquiv ?_
  rcases j with j | j
  · rw [boxPiece_inl, boxPiece_inl, hT]
  · rw [boxPiece_inr, boxPiece_inr, hg]
    rintro ⟨h4, h5⟩
    rcases exterior_notMem h₀ (Or.inr ⟨j, u, hu, rfl⟩) h4.1.le with h6 | h6
    · exact absurd h5.1 h6.not_gt
    · exact absurd h5.2 h6.not_gt

/-- The tangles that a surface shows between two times can be closed, if their ends do not move. -/
theorem isClosable_of_isTrace {n m : ℕ} {ε : Fin n ⊕ Fin m → Bool} {F G : TangleMovie.Frame ε}
    {A : Set ((ℝ × ℝ × ℝ) × ℝ)} {r t : ℝ} {Φ : ℝ → TangleB F.numArcs F.numCircles}
    {a b : Fin F.numArcs ≃ Fin k₀} (h₀ : HasRays T₀) (h : TangleMovie.IsTrace A F G r t Φ)
    (hw : F.tangle.width = T₀.width) (hab : EndsAgree T₀ F.tangle a b)
    (he : ∀ τ ∈ Icc r t, ∀ i, (Φ τ).arc i 0 = F.tangle.arc i 0 ∧
      (Φ τ).arc i 1 = F.tangle.arc i 1) : IsClosable T₀ Φ a b r t := by
  obtain ⟨h1, h2, -, h3⟩ := h
  have hw' : ∀ τ, (Φ τ).width = F.tangle.width := fun τ => by
    rw [← h2, h1.1, h1.1 r]
  have hh' : ∀ τ, (Φ τ).height = F.tangle.height := fun τ => by
    rw [← h2, h1.2.1, h1.2.1 r]
  exact {
    isSmoothFamily := h1
    hasRays₀ := h₀
    hasRays := fun τ hτ => hasRays (h3 τ hτ).1
    endsAgree := fun τ hτ => ⟨(hh' τ).trans hab.height,
      fun i => (he τ hτ i).1.trans (hab.start i), fun i => (he τ hτ i).2.trans (hab.stop i)⟩
    width_eq := fun τ => (hw' τ).trans hw }

section Closed

variable {n m k₁ l₁ : ℕ} {ε : Fin n ⊕ Fin m → Bool} {F G : TangleMovie.Frame ε} {r t : ℝ}
  {T₁ : TangleB k₁ l₁} {S : TangleMovie.TangleCobordism T₀ T₁}
  {R : F.diagram.Mark → G.diagram.Mark → Prop} {X Y : Σ P : PD, P.Orientation} {F' : Knot.Frame X}
  {G' : Knot.Frame Y} {E : Knot.LinkCobordism F'.link G'.link} {a b : Fin F.numArcs ≃ Fin k₀}
  {a' b' : Fin G.numArcs ≃ Fin k₀} {h₀ : HasRays T₀} {hF : HasRays F.tangle} {hG : HasRays G.tangle}
  {hab : EndsAgree T₀ F.tangle a b} {hab' : EndsAgree T₀ G.tangle a' b'}
  {e : Fin F'.n ≃ Fin (numCyc (closePerm F.numCircles l₀ a b))} {φ : Fin F'.n → ℝ → ℝ}
  {e' : Fin G'.n ≃ Fin (numCyc (closePerm G.numCircles l₀ a' b'))} {φ' : Fin G'.n → ℝ → ℝ}

/-- An end point of a tangle does not move with the plane, if the plane moves inside the rectangle
only. -/
theorem eq_of_mem_endLines {w h : ℝ} {p q : ℝ × ℝ × ℝ} {g : ℝ × ℝ → ℝ × ℝ}
    (hg : ∀ p ∉ Ioo 0 w ×ˢ Ioo 0 h, g p = p) (hp : p ∈ TangleB.endLines w h) (hq : q.2.1 = 0)
    (h1 : proj q = g (proj p)) : q = p := by
  have h2 : proj p ∉ Ioo 0 w ×ˢ Ioo 0 h := by
    rintro ⟨-, h3⟩
    rcases hp.2.2.2 with h4 | h4
    · exact h3.1.ne' h4
    · exact h3.2.ne h4
  rw [hg _ h2] at h1
  obtain ⟨h3, h4⟩ := Prod.ext_iff.1 h1
  exact Prod.ext h3 (Prod.ext (hq.trans hp.2.2.1.symm) h4)

/-- The closed part of a surface that shows a family of tangles between two frames is the trace of
the family of the closed tangles, which leads from the first closed frame to the second one. -/
theorem exists_closedFamily (hrt : r < t) (hr : ∀ᶠ τ in 𝓝 r, S.HasLevel F.tangle τ)
    (ht : ∀ᶠ τ in 𝓝 t, S.HasLevel G.tangle τ) {Φ : ℝ → TangleB F.numArcs F.numCircles}
    (hT : TangleMovie.IsTrace S.carrier F G r t Φ) (hcl : IsClosable T₀ Φ a b r t)
    (hE : IsClosedPart T₀ S.carrier r t E) (hF' : RunsLike F'.link (closeLink h₀ hF hab) e φ)
    (hG' : RunsLike G'.link (closeLink h₀ hG hab') e' φ') {t₀ : ℝ} (ht₀ : t₀ ∈ Ioo r t) :
    ∃ (θ : ℝ → ℝ) (hI : ∀ u, θ u ∈ Icc r t)
      (Λ : ℝ → Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) F'.n),
      θ 1 = t ∧ (∀ u ∈ Icc (0 : ℝ) 1, θ u = t₀ ↔ r + (t - r) * u = t₀) ∧
      (∀ u i s, Λ u i s = hcl.link (hI u) (e i) (φ i s)) ∧
      (∀ i, ContDiff ℝ ∞ fun p : ℝ × ℝ => Λ p.1 i p.2) ∧ Λ 0 = F'.link ∧
      (∀ u ∈ Icc (0 : ℝ) 1, ∀ x, (x, u) ∈ E.carrier ↔ x ∈ (Λ u).carrier) ∧
      ∃ e φ, RunsLike G'.link (Λ 1) e φ := by
  obtain ⟨θ, hI, hθ, hθ0, hθ1, hθt, hlev⟩ := hcl.exists_time hE hrt
    (fun τ hτ => (hT.2.2.2 τ hτ).2)
    (hr.mono fun τ h1 x => (h1.2.2.2.1 x).trans (hr.self_of_nhds.2.2.2.1 x).symm)
    (ht.mono fun τ h1 x => (h1.2.2.2.1 x).trans (ht.self_of_nhds.2.2.2.1 x).symm) ht₀
  refine ⟨θ, hI, fun u => linkAlong (hcl.link (hI u)) e hF'.isCircleReparam, hθ1, hθt,
    fun _ _ _ => rfl, fun i => ?_, ?_, fun u hu x => ?_, ?_⟩
  · exact (hcl.contDiff_link hθ hI (e i)).comp (f := fun p : ℝ × ℝ => (p.1, φ i p.2))
      (contDiff_fst.prodMk ((hF'.isCircleReparam i).1.comp contDiff_snd))
  · refine Knot.Link.ext fun i s => ?_
    have h1 : hcl.link (hI 0) = closeLink h₀ hF hab :=
      hcl.link_eq (hI 0) ((congrArg Φ hθ0).trans hT.2.1)
    exact (congrArg (fun L => Knot.Link.toFun L (e i) (φ i s)) h1).trans (hF'.apply_eq i s).symm
  · rw [hlev u hu, (runsLike_linkAlong _).carrier_eq]
  · obtain ⟨e₁, he₁⟩ := hT.2.2.1
    have ht' : Φ (θ 1) = Φ t := congrArg Φ hθ1
    rw [← ht'] at he₁
    obtain ⟨e₂, φ₂, h₂⟩ := exists_runsLike_closeLink he₁ h₀ (hcl.hasRays _ (hI 1)) hG
      (hcl.endsAgree _ (hI 1)) hab'
    exact ⟨_, _, hG'.trans (h₂.trans (runsLike_linkAlong hF'.isCircleReparam).symm)⟩

/-- **A closed isotopy of the plane moves the diagram of the closed tangle.** -/
theorem exists_isMovedBy (hrt : r < t) (hr : ∀ᶠ τ in 𝓝 r, S.HasLevel F.tangle τ)
    (ht : ∀ᶠ τ in 𝓝 t, S.HasLevel G.tangle τ)
    (h : TangleMovie.IsPlaneIsotopy S.carrier F G r t R) (hE : IsClosedPart T₀ S.carrier r t E)
    (hF' : RunsLike F'.link (closeLink h₀ hF hab) e φ)
    (hG' : RunsLike G'.link (closeLink h₀ hG hab') e' φ') :
    ∃ g : (ℝ × ℝ) ≃ₘ⟮𝓘(ℝ, ℝ × ℝ), 𝓘(ℝ, ℝ × ℝ)⟯ (ℝ × ℝ), (∀ p ∉ F.rectangle, g p = p) ∧
      (∀ x y, R x y ↔ proj (G.place y) = g (proj (F.place x))) ∧
      IsMovedBy F' G' E (planeMap g) := by
  obtain ⟨Φ, g, hT, -, -, hfix, hproj, hR, -, -⟩ := h
  refine ⟨g t, hfix t, hR, ?_⟩
  obtain ⟨hw, hh, -, -, -⟩ := hr.self_of_nhds
  have hcl : IsClosable T₀ Φ a b r t := isClosable_of_isTrace h₀ hT hw hab fun τ hτ i =>
    ⟨eq_of_mem_endLines (g := g τ) (hfix τ) (F.tangle.arc_zero_mem i) ((Φ τ).arc_zero_mem i).2.2.1
      (hproj τ hτ (Sum.inl i) 0), eq_of_mem_endLines (g := g τ) (hfix τ) (F.tangle.arc_one_mem i)
      ((Φ τ).arc_one_mem i).2.2.1 (hproj τ hτ (Sum.inl i) 1)⟩
  obtain ⟨θ, hI, Λ, hθ1, -, hΛ, hsm, h0, hlev, e₁, φ₁, h1⟩ := exists_closedFamily hrt hr ht hT hcl
    hE hF' hG' (t₀ := (r + t) / 2) ⟨by linarith, by linarith⟩
  have hm : ∀ u i s, vertProj (Λ u i s) = planeMap (g (θ u)) (F'.diagram i s) := fun u i s => by
    rw [hΛ, F'.isProjectionOf.1, hF'.apply_eq]
    refine vertProj_closeLink_of_moved h₀ hF (hcl.hasRays _ (hI u)) hab (hcl.endsAgree _ (hI u))
      (fun p hp => hfix _ p ?_) (hproj _ (hI u)) _ _
    rwa [TangleMovie.Frame.rectangle, hw, hh]
  refine ⟨Λ, _, _, isParallel_of_moved hsm h0 h1 (fun u _ => (planeMap (g (θ u))).injective)
    fun u _ => hm u, hlev, fun u _ => ?_, fun i s => by rw [hm, hθ1]⟩
  exact exists_isProjectionOf_of_moved (L := F'.link) (planeMap (g (θ u)))
    (fun i s => by rw [hm, F'.isProjectionOf.1]) ⟨_, F'.isProjectionOf⟩

/-- **Where the tangle rests, the closed tangle rests.** -/
theorem isMovedBy_id (hw : F.tangle.width = T₀.width)
    (hS : ∀ τ ∈ Icc r t, ∀ x, (x, τ) ∈ S.carrier ↔ x ∈ longCarrier F.tangle) (hrt : r < t)
    (hT : G.IsTangle F.tangle) (hE : IsClosedPart T₀ S.carrier r t E)
    (hF' : RunsLike F'.link (closeLink h₀ hF hab) e φ)
    (hG' : RunsLike G'.link (closeLink h₀ hG hab') e' φ') : IsMovedBy F' G' E id := by
  obtain ⟨e₁, he₁⟩ := hT
  obtain ⟨e₂, φ₂, h₂⟩ := exists_runsLike_closeLink he₁ h₀ hF hG hab hab'
  refine ⟨fun _ => F'.link, _, _, isParallel_of_moved (H := fun _ => id)
    (fun i => (F'.link.contDiff i).comp contDiff_snd) rfl (hG'.trans (h₂.trans hF'.symm))
    (fun _ _ => Function.injective_id) fun _ _ i s => (F'.isProjectionOf.1 i s).symm,
    fun u hu x => ?_, fun _ _ => ⟨_, F'.isProjectionOf⟩, fun i s => (F'.isProjectionOf.1 i s).symm⟩
  rw [hE.mem_iff_closeLink h₀ hF hab hw hu, hF'.carrier_eq]
  have h7 := mul_nonneg (sub_pos.2 hrt).le hu.1
  have h8 := mul_le_of_le_one_right (sub_pos.2 hrt).le hu.2
  exact hS _ ⟨by linarith, by linarith⟩

/-- **When a mark is erased or added, the closed tangle rests.** -/
theorem isMovedBy_id_of_isErasure (hw : F.tangle.width = T₀.width) (hrt : r < t)
    (h : TangleMovie.IsErasure S.carrier F G r t R ∨
      TangleMovie.IsErasure S.carrier G F r t (flip R)) (hE : IsClosedPart T₀ S.carrier r t E)
    (hF' : RunsLike F'.link (closeLink h₀ hF hab) e φ)
    (hG' : RunsLike G'.link (closeLink h₀ hG hab') e' φ') : IsMovedBy F' G' E id := by
  rcases h with ⟨⟨-, hS⟩, hT, -⟩ | ⟨⟨-, hS⟩, ⟨e₁, he₁⟩, -⟩
  · exact isMovedBy_id hw (fun τ hτ x => hS τ hτ x (notMem_empty _)) hrt hT hE hF' hG'
  · have he : ∀ i, F.tangle.curve i = G.tangle.curve (e₁.symm i) := fun i => by
      rw [he₁, Equiv.apply_symm_apply]
    have hl : longCarrier F.tangle = longCarrier G.tangle :=
      iUnion_congr_of_surjective e₁.symm e₁.symm.surjective fun i => by rw [he]
    exact isMovedBy_id hw (fun τ hτ x => by rw [hS τ hτ x (notMem_empty _), hl]) hrt ⟨_, he⟩ hE hF'
      hG'

end Closed

end FurtherTheorems.TangleCobordism
