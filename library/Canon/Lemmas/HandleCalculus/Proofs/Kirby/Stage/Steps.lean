/-
Isotopies and slides in the column level change the diagrams read by moves only.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Kirby.Level.NodeMoves
import Canon.Lemmas.HandleCalculus.Proofs.Kirby.Stage.Invisible
import Canon.Lemmas.HandleCalculus.Proofs.Kirby.Stage.Regions

/-!
# Steps in a level read through a diffeomorphism

Systems of tubes in a level joined by isotopies and slides, carried by one diffeomorphism of a
copy of the level, draw diagrams related by moves.  Between two steps the systems are put in
general position by an isotopy of the copy.

## Main results

* `HandleCalculus.IsLevelCopy.areMoveRelated_of_areStepRelated`
* `HandleCalculus.Calculus.areMoveRelated_of_areStepRelated`
-/

noncomputable section

open Set Function
open scoped Manifold ContDiff Topology
open Canon (SpatialFramedLink ClosedOrientedManifold SphereThree)
open HandleCalculus.Cerf (IsTubes)
open HandleCalculus.Calculus (AreStepRelated isTubes_comp_diffeomorph exists_isotopic_isReadable
  areReadRelated_comp_of_isotopic)

namespace HandleCalculus

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M]
  [IsManifold (𝓡 4) ∞ M] {N : Cerf.Node M} {o : Manifold.Orientation (𝓡 4) M}
  {Y : ClosedOrientedManifold 3} {j : Y.carrier → M} {F : SpatialFramedLink}
  {τ : Fin F.numComponents → ℝ × ℂ → E3} {ψ : SphereThree → Y.carrier}
  {σ : Fin F.numComponents → ℝ × ℂ → Y.carrier} {m m' : ℕ}

/-- Renumbered readable tubes are readable. -/
theorem IsReadable.comp_equiv {T : Fin m' → ℝ × ℂ → Y.carrier} (h : IsReadable F ψ T)
    (e : Fin m ≃ Fin m') : IsReadable F ψ fun i => T (e i) where
  cores := ⟨fun _ => h.cores.contMDiff _, fun _ => h.cores.periodic _,
    fun _ => h.cores.mfderiv_bijective _, fun _ _ s t eq =>
      let ⟨hil, hn⟩ := h.cores.injective _ _ s t eq
      ⟨e.injective hil, hn⟩⟩
  mem i := h.mem (e i)

/-- **A slide carried by a diffeomorphism** of a copy of the level is a slide. -/
theorem IsLevelCopy.isSlideAlong_carry [Nonempty Y.carrier] (hj : IsLevelCopy N o Y j)
    (hN : N.IsRegular) (f : Y.carrier ≃ₘ⟮𝓡 3, 𝓡 3⟯ Y.carrier) {A B : Cerf.Node M}
    (hA : A.IsRegular) (hl : A.level = N.level) {e : Fin A.count ≃ Fin B.count}
    {i i₂ : Fin A.count} {Φ : ℂ × ℝ → M} (h : A.IsSlideAlong B e i i₂ Φ) :
    Cerf.Node.IsSlideAlong ⟨N.cut, A.count, fun l p => j (f (invFun j (A.tube l p)))⟩
      ⟨N.cut, B.count, fun l p => j (f (invFun j (B.tube l p)))⟩ e i i₂
      fun p => j (f (invFun j (Φ p))) := by
  obtain ⟨hne, hΦ, hΦi, hΦd, hΦl, hdis, hkeep, htube, hin, hline, hfar⟩ := h
  have hΦN : MapsTo Φ Cerf.slideDomain N.level := fun p hp => hl ▸ hΦl hp
  have hinj : ∀ x ∈ N.level, ∀ y ∈ N.level,
      j (f (invFun j x)) = j (f (invFun j y)) → x = y := fun x hx y hy e' => by
    rw [← hj.apply_invFun hx, f.injective (hj.2.1.injective e'), hj.apply_invFun hy]
  have hmem : ∀ l p, A.tube l p ∈ N.level := fun l p => hl ▸ hA.isTubeSystem.mem l p
  have hcarry : ∀ l x, j (f (invFun j (A.tube l x))) ∈
      (fun p => j (f (invFun j (Φ p)))) '' Cerf.slideDomain →
        A.tube l x ∈ Φ '' Cerf.slideDomain := fun l x ⟨p, hp, e'⟩ =>
    ⟨p, hp, hinj _ (hΦN hp) _ (hmem l x) e'⟩
  have hg : ContMDiffOn 𝓘(ℝ, ℂ × ℝ) (𝓡 3) ∞ (invFun j ∘ Φ) Cerf.slideDomain :=
    hj.contMDiffOn_invFun hN hΦ hΦN
  refine ⟨hne, hj.1.comp_contMDiffOn (f.contMDiff.comp_contMDiffOn hg),
    fun a ha b hb e' => hΦi ha hb (hinj _ (hΦN ha) _ (hΦN hb) e'), fun p hp => ?_,
    fun p _ => hj.2.2.1 ▸ mem_range_self _, fun l h1 h2 => ?_,
    fun l hl' => funext fun p => congrArg (fun x => j (f (invFun j x))) (congrFun (hkeep l hl') p),
    fun s w hw => congrArg (fun x => j (f (invFun j x))) (htube s w hw),
    fun s w hw hx => hin s w hw (hcarry i _ hx),
    fun x w hx hw => ⟨congrArg (fun x => j (f (invFun j x))) (hline x w hx hw).1,
      congrArg (fun x => j (f (invFun j x))) (hline x w hx hw).2⟩,
    fun s w hw hs => congrArg (fun x => j (f (invFun j x))) (hfar s w hw hs)⟩
  · have hnhds := Detour.isOpen_slideDomain.mem_nhds hp
    have hgp := (hg p hp).contMDiffAt hnhds
    have hb : Bijective (mfderiv 𝓘(ℝ, ℂ × ℝ) (𝓡 3) (invFun j ∘ Φ) p) :=
      hj.bijective_mfderiv (by simp [Complex.finrank_real_complex])
        (hgp.mdifferentiableAt (by simp))
        (Filter.eventually_of_mem hnhds fun q hq => hj.apply_invFun (hΦN hq)) (hΦd p hp)
    have hfg := f.contMDiff.contMDiffAt.comp p hgp
    rw [show (fun q => j (f (invFun j (Φ q)))) = j ∘ (f ∘ (invFun j ∘ Φ)) from rfl,
      mfderiv_comp p (hj.1.mdifferentiableAt (by simp)) (hfg.mdifferentiableAt (by simp)),
      mfderiv_comp p (f.contMDiff.mdifferentiableAt (by simp))
        (hgp.mdifferentiableAt (by simp))]
    exact (hj.2.2.2.1 _).comp
      (((f.isLocalDiffeomorph _).mfderivToContinuousLinearEquiv (by simp)).injective.comp hb.1)
  · refine disjoint_left.2 fun y hy hy' => ?_
    obtain ⟨x, hx, rfl⟩ := hy'
    exact disjoint_left.1 (hdis l h1 h2) (hcarry l x hy) ⟨x, hx, rfl⟩

variable (g : F.toLink.IsSurgeryGluing Y.orientation τ ψ σ)
  (hτ : F.toLink.HasTubeFramings τ F.framingNumber)

include hτ

/-- One step carried by a diffeomorphism relates the diagrams read. -/
theorem IsLevelCopy.areMoveRelated_of_step (hj : IsLevelCopy N o Y j) (hN : N.IsRegular)
    {A B : Cerf.Node M} (hA : A.IsRegular) (hl : A.level = N.level)
    (h : A.IsTubeIsotopy B ∨ A.IsSlide B) {S : Fin A.count → ℝ × ℂ → Y.carrier}
    {S' : Fin B.count → ℝ × ℂ → Y.carrier} (hS : IsTubes S) (hS' : IsTubes S')
    (eS : (fun i p => j (S i p)) = A.tube) (eS' : (fun i p => j (S' i p)) = B.tube)
    (f : Y.carrier ≃ₘ⟮𝓡 3, 𝓡 3⟯ Y.carrier) (hr : IsReadable F ψ fun i => f ∘ S i)
    (hr' : IsReadable F ψ fun i => f ∘ S' i) :
    AreMoveRelated (readPair g hr) (pairDots (isApart_readLink g hr)) (readPair g hr')
      (pairDots (isApart_readLink g hr')) := by
  suffices ∃ e : Fin A.count ≃ Fin B.count,
      AreReadRelated g (fun i => f ∘ S i) fun i => f ∘ S' (e i) by
    obtain ⟨e, he⟩ := this
    exact (he hr (hr'.comp_equiv e)).trans
      (areMoveRelated_readPair_renumber g (T' := fun i => f ∘ S' i) e (hr'.comp_equiv e) hr')
  have hSA : ∀ i p, j (S i p) = A.tube i p := fun i p => congrFun (congrFun eS i) p
  have hSB : ∀ i p, j (S' i p) = B.tube i p := fun i p => congrFun (congrFun eS' i) p
  rcases h with ⟨-, -, e, H, hH, hsys, hH0, hH1⟩ | ⟨-, -, e, i, i₂, Φ, hsl⟩
  · refine ⟨e, ?_⟩
    choose G hG hjG using fun i => hj.exists_lift hN
      (J := 𝓘(ℝ, ℝ).prod (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ))) (hH i) fun q => hl ▸ (hsys q.1).mem i q.2
    have hGt : ∀ u, IsTubes fun i q => G i (u, q) := fun u =>
      hj.isTubes hN (by simpa only [hjG] using hl ▸ hsys u)
    have e0 : ∀ i, (fun q => G i (0, q)) = S i := fun i => funext fun q => hj.2.1.injective
      ((hjG i (0, q)).trans ((congrFun (congrFun hH0 i) q).trans (hSA i q).symm))
    have e1 : ∀ i, (fun q => G i (1, q)) = S' (e i) := fun i => funext fun q => hj.2.1.injective
      ((hjG i (1, q)).trans ((congrFun (hH1 i) q).trans (hSB (e i) q).symm))
    have := areReadRelated_of_isotopy g hτ (H := fun u i => f ∘ fun q => G i (u, q))
      (fun i => f.contMDiff.comp (hG i)) fun u => isTubes_comp_diffeomorph (hGt u) f
    simpa only [e0, e1] using this
  · have : Nonempty Y.carrier := ⟨S i (0, 0)⟩
    let A₁ : Cerf.Node M := ⟨N.cut, A.count, fun l p => j (f (S l p))⟩
    let B₁ : Cerf.Node M := ⟨N.cut, B.count, fun l p => j (f (S' l p))⟩
    have hA₁ : A₁.IsRegular := ⟨hN.contMDiff_cut, hN.mfderiv_ne_zero,
      hj.isTubeSystem (isTubes_comp_diffeomorph hS f)⟩
    have hB₁ : B₁.IsRegular := ⟨hN.contMDiff_cut, hN.mfderiv_ne_zero,
      hj.isTubeSystem (isTubes_comp_diffeomorph hS' f)⟩
    have hsl₁ : A₁.IsSlide B₁ := by
      refine ⟨rfl, rfl, e, i, i₂, fun p => j (f (invFun j (Φ p))), ?_⟩
      have hcy : ∀ y, j (f (invFun j (j y))) = j (f y) := fun y =>
        congrArg (j ∘ f) (leftInverse_invFun hj.2.1.injective y)
      have eA : (fun l p => j (f (invFun j (A.tube l p)))) = A₁.tube :=
        funext fun l => funext fun p => hSA l p ▸ hcy _
      have eB : (fun l p => j (f (invFun j (B.tube l p)))) = B₁.tube :=
        funext fun l => funext fun p => hSB l p ▸ hcy _
      have := hj.isSlideAlong_carry hN f hA hl hsl
      rw [eA, eB] at this
      exact this
    exact IsLevelCopy.exists_areReadRelated_of_isSlide (N := A₁) (N' := B₁)
      (T := fun l => f ∘ S l) (T' := fun l => f ∘ S' l) hj hA₁ hB₁ g hτ rfl rfl hsl₁

/-- **Steps carried by a diffeomorphism of a copy of the level** relate the diagrams read. -/
theorem IsLevelCopy.areMoveRelated_of_areStepRelated (hj : IsLevelCopy N o Y j)
    (hN : N.IsRegular) {A B : Cerf.Node M} (hs : AreStepRelated A B) (hl : A.level = N.level)
    {S : Fin A.count → ℝ × ℂ → Y.carrier} {S' : Fin B.count → ℝ × ℂ → Y.carrier}
    (hS : IsTubes S) (hS' : IsTubes S') (eS : (fun i p => j (S i p)) = A.tube)
    (eS' : (fun i p => j (S' i p)) = B.tube) (f : Y.carrier ≃ₘ⟮𝓡 3, 𝓡 3⟯ Y.carrier)
    (hr : IsReadable F ψ fun i => f ∘ S i) (hr' : IsReadable F ψ fun i => f ∘ S' i) :
    AreMoveRelated (readPair g hr) (pairDots (isApart_readLink g hr)) (readPair g hr')
      (pairDots (isApart_readLink g hr')) := by
  let R : Cerf.Node M → Prop := fun A => A.level = N.level ∧
    ∃ S : Fin A.count → ℝ × ℂ → Y.carrier, IsTubes S ∧ (fun i p => j (S i p)) = A.tube
  suffices (R A ↔ R B) ∧ (A.level = N.level →
      ∀ (S : Fin A.count → ℝ × ℂ → Y.carrier) (S' : Fin B.count → ℝ × ℂ → Y.carrier),
        IsTubes S → IsTubes S' → (fun i p => j (S i p)) = A.tube →
        (fun i p => j (S' i p)) = B.tube → ∀ (f : Y.carrier ≃ₘ⟮𝓡 3, 𝓡 3⟯ Y.carrier)
          (hr : IsReadable F ψ fun i => f ∘ S i) (hr' : IsReadable F ψ fun i => f ∘ S' i),
          AreMoveRelated (readPair g hr) (pairDots (isApart_readLink g hr)) (readPair g hr')
            (pairDots (isApart_readLink g hr'))) from
    this.2 hl S S' hS hS' eS eS' f hr hr'
  clear hl hS hS' eS eS' hr hr' f S S'
  induction hs with
  | rel A B h =>
    have hlev : B.level = A.level := by rcases h.2.2 with h' | h' <;> exact h'.2.1
    have lift : ∀ C : Cerf.Node M, C.IsRegular → C.level = N.level → R C := fun C hC hl => by
      choose S _ hjS using fun i => hj.exists_lift hN (hC.isTubeSystem.contMDiff i)
        fun p => hl ▸ hC.isTubeSystem.mem i p
      have e : (fun i p => j (S i p)) = C.tube := funext fun i => funext fun p => hjS i p
      exact ⟨hl, S, hj.isTubes hN (e.symm ▸ hl ▸ hC.isTubeSystem), e⟩
    exact ⟨⟨fun r => lift B h.2.1 (hlev.trans r.1), fun r => lift A h.1 (hlev.symm.trans r.1)⟩,
      fun hl S S' hS hS' eS eS' =>
        hj.areMoveRelated_of_step g hτ hN h.1 hl h.2.2 hS hS' eS eS'⟩
  | refl A =>
    refine ⟨Iff.rfl, fun _ S S' _ _ eS eS' f hr hr' => ?_⟩
    obtain rfl : S = S' := funext fun i => funext fun p =>
      hj.2.1.injective (congrFun (congrFun (eS.trans eS'.symm) i) p)
    exact AreMoveRelated.refl _ _
  | symm A B _ ih =>
    exact ⟨ih.1.symm, fun hl S S' hS hS' eS eS' f hr hr' =>
      (ih.2 (ih.1.2 ⟨hl, S, hS, eS⟩).1 S' S hS' hS eS' eS f hr' hr).symm⟩
  | trans A B C _ _ ih ih' =>
    refine ⟨ih.1.trans ih'.1, fun hl S S'' hS hS'' eS eS'' f hr hr'' => ?_⟩
    obtain ⟨hlB, S', hS', eS'⟩ := ih.1.1 ⟨hl, S, hS, eS⟩
    obtain ⟨h, hh, hread⟩ := exists_isotopic_isReadable g isOpen_univ
      (ι := Option Bool) (m := fun x => x.elim B.count fun b => cond b A.count C.count)
      (fun _ => f) (T := fun x => match x with
        | none => S'
        | some true => S
        | some false => S'')
      (fun x => match x with
        | none => hS'
        | some true => hS
        | some false => hS'')
      fun _ _ _ _ _ => mem_univ _
    have h₁ : IsReadable F ψ fun i => h.trans f ∘ S i := hread (some true)
    have h₂ : IsReadable F ψ fun i => h.trans f ∘ S' i := hread none
    have h₃ : IsReadable F ψ fun i => h.trans f ∘ S'' i := hread (some false)
    have a₁ := areReadRelated_comp_of_isotopic g hτ hh hS f hr h₁
    have a₄ := (areReadRelated_comp_of_isotopic g hτ hh hS'' f hr'' h₃).symm
    exact a₁.trans ((ih.2 hl S S' hS hS' eS eS' _ h₁ h₂).trans
      ((ih'.2 hlB S' S'' hS' hS'' eS' eS'' _ h₂ h₃).trans a₄))

end HandleCalculus

namespace HandleCalculus.Calculus

private abbrev E4 := EuclideanSpace ℝ (Fin 4)

variable {k n d d' : ℕ} {A : E4 ≃ₗᵢ[ℝ] E4} {α β m : ℝ → ℝ} {c : Fin n → ℂ}
  {Y : ClosedOrientedManifold 3} {j : Y.carrier → E4} {ψ : SphereThree → Y.carrier}
  {σ : Fin n → ℝ × ℂ → Y.carrier}

/-- **Steps in the column level carried by a diffeomorphism** relate the diagrams read. -/
theorem areMoveRelated_of_areStepRelated (h : IsColumnLevel k c Y j A ψ σ α β m)
    (φ : Y.carrier ≃ₘ⟮𝓡 3, 𝓡 3⟯ Y.carrier) {T : Fin d → ℝ × ℂ → Y.carrier}
    {T' : Fin d' → ℝ × ℂ → Y.carrier} (hT : IsTubes T) (hT' : IsTubes T')
    (hs : AreStepRelated (tubeNode k c j T) (tubeNode k c j T'))
    (hr : IsReadable (roundFramedLink h.circles) ψ fun i => φ ∘ T i)
    (hr' : IsReadable (roundFramedLink h.circles) ψ fun i => φ ∘ T' i) :
    AreMoveRelated (readPair h.gluing hr) (pairDots (isApart_readLink h.gluing hr))
      (readPair h.gluing hr') (pairDots (isApart_readLink h.gluing hr')) :=
  h.isLevelCopy.areMoveRelated_of_areStepRelated h.gluing (hasTubeFramings_roundTube h.circles)
    (isRegular_cut h.cutData) hs rfl hT hT' rfl rfl φ hr hr'

end HandleCalculus.Calculus

end
