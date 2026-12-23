/-
Twin pieces joined along runs with finitely many events.
-/
import Canon.Lemmas.FurtherProofs.LasagnaBraid.Proofs.TwinRegular

/-!
# Twin pieces along runs with events

Along twin families whose shadow is regular outside finitely many times, twin pieces over short
intervals round those times join with the regular runs between them to one twin piece over the
whole interval.

## Main results

* `KhovanovStudies.LasagnaBraid.isTwinPiece_congr`: twin pieces go along isotopic isotopies.
* `KhovanovStudies.LasagnaBraid.isTwinPiece_alongTo_trans`: twin pieces over adjacent intervals join.
* `KhovanovStudies.LasagnaBraid.isTwinPiece_of_events`: **twin pieces join along finitely many
  events.**
-/

noncomputable section

open Set Filter GlFoam FoamCat FoamCat.DrawingCode Knot
open FloerLinks FloerLinks.Sweep FurtherProofs.LasagnaBraid
open scoped Manifold Topology

namespace KhovanovStudies.LasagnaBraid

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 200000

variable {N : ℕ} {k : Type} [CommRing k] {n : ℕ}

/-- A twin piece is one for isotopic isotopies. -/
theorem isTwinPiece_congr {L L' K K' : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n}
    {f f' : Link.Isotopy L L'} {g g' : Link.Isotopy K K'} {M M' : Fin 2 → Fin n × ℝ}
    (hf : f.IsIsotopic f') (hg : g.IsIsotopic g') (h : IsTwinPiece N k f g M M') :
    IsTwinPiece N k f' g' M M' := fun a b x y x' y' ha hb =>
  (h a b x y x' y' ha hb).elim fun F hF => hF.elim fun G p =>
    ⟨F, G, p.1, p.2.1, p.2.2.1, p.2.2.2.1, p.2.2.2.2.1,
      isMovieMap_of_isIsotopic hf p.2.2.2.2.2.1, isMovieMap_of_isIsotopic hg p.2.2.2.2.2.2⟩

variable {Q R : ℝ → Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n}

/-- Twin pieces over adjacent intervals join at a regular time at which the families are twins. -/
theorem isTwinPiece_alongTo_trans (hQ : Link.IsLinkFamily Q) (hR : Link.IsLinkFamily R)
    {s a t : ℝ} {M M' M'' : Fin 2 → Fin n × ℝ} (htwin : IsTwinAt (Q a) (R a) M')
    (hreg : ∃ P : Diagram.PlaneDiagram n, P.IsProjectionOf (Q a))
    (h₁ : IsTwinPiece N k (Link.Isotopy.alongTo hQ (rfl : Q s = Q s) (rfl : Q a = Q a))
      (Link.Isotopy.alongTo hR (rfl : R s = R s) (rfl : R a = R a)) M M')
    (h₂ : IsTwinPiece N k (Link.Isotopy.alongTo hQ (rfl : Q a = Q a) (rfl : Q t = Q t))
      (Link.Isotopy.alongTo hR (rfl : R a = R a) (rfl : R t = R t)) M' M'') :
    IsTwinPiece N k (Link.Isotopy.alongTo hQ (rfl : Q s = Q s) (rfl : Q t = Q t))
      (Link.Isotopy.alongTo hR (rfl : R s = R s) (rfl : R t = R t)) M M'' :=
  isTwinPiece_congr (Link.Isotopy.isIsotopic_along_trans hQ s a t)
    (Link.Isotopy.isIsotopic_along_trans hR s a t) (h₁.trans htwin hreg h₂)

/-- **Twin pieces join along finitely many events.**  Off the events `E` of the interval the shadow
is regular and the families are twins with marks that move continuously; round each event short
intervals are twin pieces. -/
theorem isTwinPiece_of_events (hN : 2 ≤ N) (hQ : Link.IsLinkFamily Q) (hR : Link.IsLinkFamily R)
    {A : Fin 2 → Fin n} {μ : Fin 2 → ℝ → ℝ} {E : Finset ℝ} {s t : ℝ} (hst : s ≤ t)
    (hE : ↑E ⊆ Ioo s t) (hμ : ∀ e, ContinuousOn (μ e) (Icc s t))
    (hreg : ∀ u ∈ Icc s t, u ∉ E → ∃ P : Diagram.PlaneDiagram n, P.IsProjectionOf (Q u))
    (htwin : ∀ u ∈ Icc s t, u ∉ E → IsTwinAt (Q u) (R u) fun e => (A e, μ e u))
    (hevent : ∀ e ∈ E, ∀ᶠ a in 𝓝[<] e, ∀ᶠ b in 𝓝[>] e,
      IsTwinPiece N k (Link.Isotopy.alongTo hQ (rfl : Q a = Q a) (rfl : Q b = Q b))
        (Link.Isotopy.alongTo hR (rfl : R a = R a) (rfl : R b = R b))
        (fun i => (A i, μ i a)) fun i => (A i, μ i b)) :
    IsTwinPiece N k (Link.Isotopy.alongTo hQ (rfl : Q s = Q s) (rfl : Q t = Q t))
      (Link.Isotopy.alongTo hR (rfl : R s = R s) (rfl : R t = R t))
      (fun i => (A i, μ i s)) fun i => (A i, μ i t) := by
  induction E using Finset.induction_on_min generalizing s with
  | empty =>
    exact isTwinPiece_of_regular hN hQ hR hst (fun u hu => hreg u hu (Finset.notMem_empty u)) hμ
      fun u hu => htwin u hu (Finset.notMem_empty u)
  | insert e E hlt ih =>
    have he : e ∈ Ioo s t := hE (Finset.mem_insert_self e E)
    have ha₀ : ∀ᶠ a in 𝓝[<] e, s < a := mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds he.1)
    obtain ⟨a, hae, hsa, haE⟩ := ((hevent e (Finset.mem_insert_self e E)).and
      (ha₀.and eventually_mem_nhdsWithin)).exists
    have hb₀ : ∀ᶠ b in 𝓝[>] e, b < t := mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds he.2)
    have hb₁ : ∀ᶠ b in 𝓝[>] e, ∀ x ∈ E, b < x := (eventually_all_finset E).2 fun x hx =>
      mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (hlt x hx))
    obtain ⟨b, hab, heb, hbt, hbE⟩ :=
      (hae.and (eventually_mem_nhdsWithin.and (hb₀.and hb₁))).exists
    simp only [mem_Iio, mem_Ioi] at haE heb
    have hsub : Icc s t ⊇ Icc s a := Icc_subset_Icc le_rfl (by linarith [he.2])
    have hsub' : Icc b t ⊆ Icc s t := Icc_subset_Icc (by linarith [he.1]) le_rfl
    have hlow : ∀ u ≤ a, u ∉ insert e E := fun u hu hmem => by
      rcases Finset.mem_insert.1 hmem with rfl | hmem
      exacts [absurd hu haE.not_ge, absurd (hlt u hmem) (by linarith)]
    have hup : ∀ u, b ≤ u → u ∉ E → u ∉ insert e E := fun u hu hmem hmem' =>
      (Finset.mem_insert.1 hmem').elim (fun h => by linarith) hmem
    have hnb : b ∉ insert e E := hup b le_rfl fun h => lt_irrefl b (hbE b h)
    refine isTwinPiece_alongTo_trans hQ hR (htwin b ⟨by linarith, hbt.le⟩ hnb)
      (hreg b ⟨by linarith, hbt.le⟩ hnb) ?_
      (ih hbt.le (fun x hx => ⟨hbE x hx, (hE (Finset.mem_insert_of_mem hx)).2⟩)
        (fun i => (hμ i).mono hsub') (fun u hu hn => hreg u (hsub' hu) (hup u hu.1 hn))
        (fun u hu hn => htwin u (hsub' hu) (hup u hu.1 hn))
        fun x hx => hevent x (Finset.mem_insert_of_mem hx))
    refine isTwinPiece_alongTo_trans hQ hR (htwin a ⟨hsa.le, by linarith⟩ (hlow a le_rfl))
      (hreg a ⟨hsa.le, by linarith⟩ (hlow a le_rfl)) ?_ hab
    exact isTwinPiece_of_regular hN hQ hR hsa.le
      (fun u hu => hreg u (hsub hu) (hlow u hu.2)) (fun i => (hμ i).mono hsub)
      fun u hu => htwin u (hsub hu) (hlow u hu.2)

end KhovanovStudies.LasagnaBraid

end
