import Canon.InfinityCat.LaxSymmetricMonoidalFunctor
import Canon.Lemmas.InfinityCat.CoCartesianTransformationUnique
import Canon.Lemmas.InfinityCat.CommutativeModules.SegalCone
import Canon.Lemmas.InfinityCat.EquivalenceCalculus
import Canon.Lemmas.InfinityCat.Operators.Pointwise
import Canon.Lemmas.InfinityCat.SectionConservative
import Canon.Lemmas.InfinityCat.SegalConservative
import Canon.Lemmas.InfinityCat.TransportCalculus

/-!
# Inert partitions in symmetric monoidal infinity-categories

Let `p : C ⟶ N(Fin_*)` be a symmetric monoidal infinity-category and `α c` inert maps out of
`{*, 1, …, m}` such that every point survives exactly one of them.  The functors associated to
the `α c` are jointly an equivalence, so a family of coCartesian edges over the `α c` out of one
object is a relative product, and every family of objects over the targets is the family of
targets of such edges (Lurie, *Higher algebra*, Remark 2.1.2.19).

## Main results

* `InfinityCat.isEquivalence_pi_lift_of_partition`
* `InfinityCat.NerveCone.isColimitOver_opFunctor_map_of_partition`
* `InfinityCat.exists_coCartesian_edges_of_isEquivalence_pi_lift` and its case
  `InfinityCat.exists_coCartesian_edges_of_partition`
* `InfinityCat.IsSymmetricMonoidal.isIso_homMk_of_rho`: invertibility over an identity is
  detected on the points.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
open SSet.Truncated (HomotopyCategory)

noncomputable section

namespace InfinityCat

/-- Natural equivalences of the components give one of the maps into the product. -/
theorem AreNaturallyEquivalent.pi_lift {ι : Type*} {A : SSet.{u}} {Z : ι → SSet.{u}}
    [HasProduct Z] {f g : ∀ i, A ⟶ Z i} (h : ∀ i, AreNaturallyEquivalent (f i) (g i)) :
    AreNaturallyEquivalent (Pi.lift f) (Pi.lift g) := by
  choose H h₀ h₁ hH using h
  refine ⟨Pi.lift H, Pi.hom_ext _ _ fun i => ?_, Pi.hom_ext _ _ fun i => ?_, fun k => ?_⟩
  · rw [Category.assoc, Pi.lift_π, Pi.lift_π, h₀]
  · rw [Category.assoc, Pi.lift_π, Pi.lift_π, h₁]
  · refine isInvertibleEdge_pi _ fun i => isInvertibleEdge_of_edge_eq (f := Edge.mk' _) ?_ (hH i k)
    rw [Edge.map_edge, Edge.mk'_edge, Edge.mk'_edge, ← SSet.yonedaEquiv_comp, Category.assoc,
      Pi.lift_π]

section JointlyInvertible

variable {X S : SSet.{u}} [SSet.Quasicategory S] {p : X ⟶ S}

/-- When the functors associated to edges out of one vertex are jointly an equivalence, objects
over the targets are the targets of coCartesian edges over these out of one object. -/
theorem exists_coCartesian_edges_of_isEquivalence_pi_lift (hp : IsCoCartesianFibration p)
    {K : Type u} {s : S _⦋0⦌} {t : K → S _⦋0⦌} (φ : ∀ c, Edge s (t c))
    (G : ∀ c, (fibre p s : SSet.{u}) ⟶ fibre p (t c))
    (hG : ∀ c, IsAssociatedFunctor p (φ c) (G c)) (hE : IsEquivalence (Pi.lift G))
    (y : K → X _⦋0⦌) (hy : ∀ c, p.app _ (y c) = t c) :
    ∃ x : X _⦋0⦌, p.app _ x = s ∧ ∀ c, ∃ e : Edge x (y c),
      IsCoCartesianEdge p e.edge ∧ p.app _ e.edge = (φ c).edge := by
  have := hp.1
  have : SSet.Quasicategory X := quasicategory_of_innerFibration p
  obtain ⟨-, -, G', -, h, h₀, h₁, hh⟩ := hE
  let P : K → SSet.{u} := fun c => fibre p (t c)
  let y' : ∀ c, (P c) _⦋0⦌ := fun c => ⟨y c, (vertex_mem_fibre_iff p _ _).2 (hy c)⟩
  let w : (∏ᶜ P) _⦋0⦌ := SSet.yonedaEquiv (Pi.lift fun c => SSet.yonedaEquiv.symm (y' c))
  let x := G'.app _ w
  refine ⟨x.1, (vertex_mem_fibre_iff p _ _).1 x.2, fun c => ?_⟩
  obtain ⟨H, ⟨hH, hHc⟩, H₀, H₁⟩ := hG c
  let d := MapEdge.component h h₀ h₁ w
  let d' : Edge ((G c).app _ x).1 (y c) :=
    Edge.mk ((d.map (Pi.π P c)).map (fibre p (t c)).ι).edge
      (by
        refine (((d.map (Pi.π P c)).map (fibre p (t c)).ι).src_eq).trans ?_
        change ((Pi.π P c).app _ ((G' ≫ Pi.lift G).app _ w)).1 = _
        rw [← NatTrans.comp_app_apply, Category.assoc, Pi.lift_π]
        rfl)
      (by
        refine (((d.map (Pi.π P c)).map (fibre p (t c)).ι).tgt_eq).trans ?_
        change ((Pi.π P c).app _ w).1 = _
        rw [← SSet.yonedaEquiv_comp, Pi.lift_π, Equiv.apply_symm_apply])
  let e₀ : Edge x.1 ((G c).app _ x).1 := MapEdge.component H H₀ H₁ x
  have he₀ : p.app _ e₀.edge = (φ c).edge := by
    refine (SSet.yonedaEquiv_comp _ _).symm.trans ?_
    rw [Category.assoc, hH]
    exact component_snd_yonedaEquiv_symm _ x
  have hd'p : p.app _ d'.edge = S.σ 0 (t c) := by
    change ((fibre p (t c)).ι ≫ p).app _ (d.map (Pi.π P c)).edge = _
    rw [fibre_ι_comp]
    exact const_app_one _ _
  have hd' : IsCoCartesianEdge p d'.edge := by
    refine isCoCartesianEdge_of_invStruct p ?_
    have hi : IsInvertibleEdge (((Edge.mk' (SSet.yonedaEquiv (lift (SSet.const w) (𝟙 Δ[1]) ≫ h))).map
      (Pi.π P c)).map (fibre p (t c)).ι) := ((hh w).map _).map _
    obtain ⟨I⟩ := hi.nonempty_invStruct
    exact ⟨I.ofEq rfl⟩
  obtain ⟨T, hT₂, hT₀, hTp⟩ := exists_triangle_over p e₀.edge d'.edge
    (by rw [e₀.tgt_eq, d'.src_eq]) (S.σ 1 (φ c).edge)
    (by rw [he₀]; exact δ_comp_σ_succ_apply (1 : Fin 2) _)
    (by
      rw [hd'p]
      exact (δ_comp_σ_of_le_apply (i := (0 : Fin 2)) (j := (0 : Fin 1)) le_rfl _).trans
        (congrArg (S.σ 0) (φ c).tgt_eq))
  refine ⟨Edge.mk (X.δ 1 T) ?_ ?_, ?_, ?_⟩
  · refine (δ_comp_δ_self_apply (i := (1 : Fin 2)) T).trans ?_
    change X.δ 1 (X.δ 2 T) = _
    rw [hT₂, e₀.src_eq]
  · refine (δ_comp_δ_self_apply (i := (0 : Fin 2)) T).symm.trans ?_
    change X.δ 0 (X.δ 0 T) = _
    rw [hT₀, d'.tgt_eq]
  · exact IsCoCartesianEdge.long_of_triangle hp.1 T
      (by rw [hT₂]; exact hHc x) (by rw [hT₀]; exact hd')
  · change p.app _ (X.δ 1 T) = _
    rw [δ_naturality_apply, hTp]
    exact δ_comp_σ_self_apply (1 : Fin 2) _

end JointlyInvertible

section Partition

variable {C : SSet.{u}} {p : C ⟶ NFin.{u}} [hp : IsSymmetricMonoidal p]
variable {K : Type u} {m : ℕ} {k : K → ℕ} {α : ∀ c, FinPtd.of.{u} m ⟶ FinPtd.of (k c)}

omit hp in
/-- Behind an inert map, the projection to a point of the target is the one to its preimage. -/
theorem FinPtd.IsInert.comp_rho {c : K} (hα : FinPtd.IsInert (α c)) {z : Fin (k c)} {j : Fin m}
    (hj : α c j = some z) : α c ≫ FinPtd.rho (k c) z = FinPtd.rho m j := by
  funext i
  change (α c i).bind (FinPtd.rho (k c) z) = FinPtd.rho m j i
  rcases hi : α c i with _ | w
  · rw [Option.bind_none, FinPtd.rho, if_neg]
    rintro rfl
    exact absurd (hi.symm.trans hj) nofun
  · rw [Option.bind_some]
    change (if w = z then _ else _) = (if i = j then _ else _)
    refine if_congr ⟨?_, ?_⟩ rfl rfl
    · rintro rfl
      exact (hα w).unique hi hj
    · rintro rfl
      exact Option.some.inj (hi.symm.trans hj)

variable (hα : ∀ c, FinPtd.IsInert (α c)) (hpart : ∀ j : Fin m, ∃! c, α c j ≠ none)

include hp hα hpart in
/-- The functors associated to the maps of an inert partition are jointly an equivalence. -/
theorem isEquivalence_pi_lift_of_partition
    {G : ∀ c, (fibre p (NFin.pt m) : SSet.{u}) ⟶ fibre p (NFin.pt (k c))}
    (hG : ∀ c, IsAssociatedFunctor p (nerve.edgeMk (α c)) (G c)) : IsEquivalence (Pi.lift G) := by
  have := hp.isCoCartesianFibration.1
  obtain ⟨F, hF, hFe⟩ := hp.segal m
  choose F' hF' hF'e using fun c => hp.segal (k c)
  choose Ψ hΨ₁ hΨ₂ using fun c => (hF'e c).2.2
  choose jOf hjOf hjOfu using hα
  let pair : (Σ c, Fin (k c)) → Fin m := fun x => jOf x.1 x.2
  have hne : ∀ x : Σ c, Fin (k c), α x.1 (pair x) ≠ none := fun x h =>
    absurd (h.symm.trans (hjOf x.1 x.2)) nofun
  have hbij : Function.Bijective pair := by
    refine ⟨?_, fun j => ?_⟩
    · rintro ⟨c, z⟩ ⟨c', z'⟩ h
      obtain rfl : c = c' := (hpart (pair ⟨c, z⟩)).unique (hne ⟨c, z⟩) (h ▸ hne ⟨c', z'⟩)
      obtain rfl : z = z' := Option.some.inj
        ((hjOf c z).symm.trans ((congrArg (α c) h).trans (hjOf c z')))
      rfl
    · obtain ⟨c, hc, -⟩ := hpart j
      obtain ⟨z, hz⟩ := Option.ne_none_iff_exists'.1 hc
      exact ⟨⟨c, z⟩, (hjOfu c z j hz).symm⟩
  let e := Equiv.ofBijective pair hbij
  let P : K → SSet.{u} := fun c => fibre p (NFin.pt (k c))
  let U : SSet.{u} := fibre p (NFin.pt 1)
  let q : (Σ c, Fin (k c)) → ((∏ᶜ P) ⟶ U) := fun x => Pi.π P x.1 ≫ F' x.1 x.2
  let Q : (∏ᶜ P) ⟶ ∏ᶜ fun _ : Fin m => U := Pi.lift fun j => q (e.symm j)
  let R : (∏ᶜ fun _ : Fin m => U) ⟶ ∏ᶜ P :=
    Pi.lift fun c => Pi.lift (fun z => Pi.π (fun _ : Fin m => U) (e ⟨c, z⟩)) ≫ Ψ c
  have hQ : IsEquivalence Q := by
    refine ⟨inferInstance, hFe.2.1, R, ?_, ?_⟩
    · have h1 : 𝟙 (∏ᶜ P) = Pi.lift fun c => Pi.π P c :=
        Pi.hom_ext _ _ fun c => by rw [Pi.lift_π, Category.id_comp]
      have h2 : Q ≫ R = Pi.lift fun c => Pi.π P c ≫ Pi.lift (F' c) ≫ Ψ c := by
        refine Pi.hom_ext _ _ fun c => ?_
        rw [Category.assoc, Pi.lift_π, Pi.lift_π, ← Category.assoc, ← Category.assoc]
        refine congrArg (· ≫ Ψ c) (Pi.hom_ext _ _ fun z => ?_)
        rw [Category.assoc, Category.assoc, Pi.lift_π, Pi.lift_π, Pi.lift_π]
        exact congrArg q (e.symm_apply_apply ⟨c, z⟩)
      rw [h1, h2]
      refine AreNaturallyEquivalent.pi_lift fun c => ?_
      simpa only [Category.comp_id] using (hΨ₁ c).comp_left (Pi.π P c)
    · let A : (Σ c, Fin (k c)) → ((∏ᶜ fun _ : Fin m => U) ⟶ U) := fun x => R ≫ q x
      have h1 : 𝟙 (∏ᶜ fun _ : Fin m => U) =
          Pi.lift fun j => Pi.π (fun _ : Fin m => U) (e (e.symm j)) :=
        Pi.hom_ext _ _ fun j => by rw [Pi.lift_π, Category.id_comp, e.apply_symm_apply]
      have h2 : R ≫ Q = Pi.lift fun j => A (e.symm j) :=
        Pi.hom_ext _ _ fun j => by rw [Category.assoc, Pi.lift_π, Pi.lift_π]
      rw [h1, h2]
      refine AreNaturallyEquivalent.pi_lift fun j => ?_
      obtain ⟨c, z⟩ := e.symm j
      have h := ((hΨ₂ c).comp_left (Pi.lift fun z => Pi.π (fun _ : Fin m => U) (e ⟨c, z⟩))
        ).comp_right (Pi.π _ z)
      simp only [A, q, R]
      rw [Pi.lift_π_assoc, Category.assoc]
      simpa only [Category.assoc, Pi.lift_π, Category.comp_id] using h
  refine hQ.of_comp_right (hFe.of_areNaturallyEquivalent ?_)
  have h3 : Pi.lift G ≫ Q = Pi.lift fun j => G (e.symm j).1 ≫ F' (e.symm j).1 (e.symm j).2 :=
    Pi.hom_ext _ _ fun j => by rw [Category.assoc, Pi.lift_π, Pi.lift_π, Pi.lift_π_assoc]
  rw [h3]
  refine AreNaturallyEquivalent.pi_lift fun j => AreNaturallyEquivalent.symm ?_
  obtain ⟨⟨c, z⟩, rfl⟩ := e.surjective j
  rw [e.symm_apply_apply]
  refine IsAssociatedFunctor.areNaturallyEquivalent_comp hp.isCoCartesianFibration ?_ (hG c)
    (hF' c z) (hF (e ⟨c, z⟩))
  exact FinPtd.IsInert.comp_rho (fun w => ⟨jOf c w, hjOf c w, hjOfu c w⟩) (hjOf c z)

include hp hα hpart in
/-- **Relative products.**  A discrete cone of coCartesian edges over an inert partition is a
limit cone relative to a symmetric monoidal infinity-category. -/
theorem NerveCone.isColimitOver_opFunctor_map_of_partition [Category.{0} K] [IsDiscrete K]
    (F : nerve (Join K (Fin 1)) ⟶ C.op)
    (hs : p.app _ (opObjEquiv (F.app (op ⦋0⦌) (nerveEquiv.symm (Join.right (0 : Fin 1))))) =
      NFin.pt m)
    (hF : ∀ c, p.app _ (opObjEquiv (F.app (op ⦋1⦌)
      (ComposableArrows.mk₁ (Join.edge c (0 : Fin 1))))) = (nerve.edgeMk (α c)).edge)
    (hcart : ∀ c, IsCoCartesianEdge p
      (opObjEquiv (F.app (op ⦋1⦌) (ComposableArrows.mk₁ (Join.edge c (0 : Fin 1)))))) :
    IsColimitOver (opFunctor.map p) F := by
  choose G hG using fun c => hp.isCoCartesianFibration.exists_isAssociatedFunctor
    (show Edge (NFin.pt.{u} m) (NFin.pt (k c)) from nerve.edgeMk (α c))
  exact isColimitOver_opFunctor_map_of_isEquivalence_pi_lift hp.isCoCartesianFibration F
    (t := fun c => NFin.pt (k c)) (fun c => nerve.edgeMk (α c)) G hG
    (isEquivalence_pi_lift_of_partition hα hpart hG) hs hF hcart

include hp hα hpart in
/-- Objects over the targets of an inert partition are the targets of coCartesian edges over it
out of one object. -/
theorem exists_coCartesian_edges_of_partition (y : K → C _⦋0⦌)
    (hy : ∀ c, p.app _ (y c) = NFin.pt (k c)) :
    ∃ x : C _⦋0⦌, p.app _ x = NFin.pt m ∧ ∀ c, ∃ e : Edge x (y c),
      IsCoCartesianEdge p e.edge ∧ p.app _ e.edge = (nerve.edgeMk (α c)).edge := by
  choose G hG using fun c => hp.isCoCartesianFibration.exists_isAssociatedFunctor
    (show Edge (NFin.pt.{u} m) (NFin.pt (k c)) from nerve.edgeMk (α c))
  exact exists_coCartesian_edges_of_isEquivalence_pi_lift hp.isCoCartesianFibration
    (fun c => nerve.edgeMk (α c)) G hG (isEquivalence_pi_lift_of_partition hα hpart hG) y hy

end Partition

/-- An edge over an identity is invertible if it completes, for every point, a square of
coCartesian edges over the projection to it with an invertible edge. -/
theorem IsSymmetricMonoidal.isIso_homMk_of_rho {C : SSet.{u}} [SSet.Quasicategory C]
    (p : C ⟶ NFin.{u}) [hp : IsSymmetricMonoidal p] {n : ℕ} {a a' : C _⦋0⦌} (l : Edge a a')
    (hl : p.app _ l.edge = NFin.{u}.σ 0 (NFin.pt n))
    (h : ∀ i : Fin n, ∃ (b b' : C _⦋0⦌) (e : Edge a b) (e' : Edge a' b') (r : Edge b b'),
      IsCoCartesianEdge p e.edge ∧ IsCoCartesianEdge p e'.edge ∧
      p.app _ e.edge = (NFin.rho n i).edge ∧ p.app _ e'.edge = (NFin.rho n i).edge ∧
      p.app _ r.edge = NFin.{u}.σ 0 (NFin.pt 1) ∧
      HomotopyCategory.homMk e.toTruncated ≫ HomotopyCategory.homMk r.toTruncated =
        HomotopyCategory.homMk l.toTruncated ≫ HomotopyCategory.homMk e'.toTruncated ∧
      IsIso (HomotopyCategory.homMk r.toTruncated)) :
    IsIso (HomotopyCategory.homMk l.toTruncated) := by
  obtain ⟨F, hF, heq⟩ := hp.segal n
  exact isIso_homMk_of_pi_lift hp.isCoCartesianFibration.1 hF heq l hl h

namespace NerveCone

variable {K : Type u} [Category.{0} K] [IsDiscrete K] {X : SSet.{u}}

/-- A family of edges into one object is a cone on a discrete category. -/
theorem exists_of_edges {x : X _⦋0⦌} {y : K → X _⦋0⦌} (e : ∀ c, Edge (y c) x) :
    ∃ F : nerve (Join K (Fin 1)) ⟶ X,
      F.app (op ⦋0⦌) (nerveEquiv.symm (Join.right (0 : Fin 1))) = x ∧
        ∀ c, F.app (op ⦋1⦌) (ComposableArrows.mk₁ (Join.edge c (0 : Fin 1))) = (e c).edge := by
  let A : (nerve (Join K (Fin 1))).Subcomplex := Subcomplex.range (freeChain K 0)
  let one : X ⟶ Δ[0] := SSet.stdSimplex.isTerminalObj₀.from X
  obtain ⟨H, hA, hc, -⟩ := exists_glue_family A (fun c => leftChain c) (SSet.const x)
    (fun c => SSet.yonedaEquiv.symm (e c).edge) one
    (SSet.stdSimplex.isTerminalObj₀.from _) (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _)
    (fun c => SSet.stdSimplex.isTerminalObj₀.hom_ext _ _)
    (fun c d z hz => by
      obtain ⟨y, hy⟩ := id hz
      have hz' : z = (Δ[1] : SSet.{u}).map (SimplexCategory.const d.unop ⦋0⦌ 0).op
          (SSet.stdSimplex.obj₀Equiv.symm 1) := by
        refine SSet.stdSimplex.ext _ _ fun i => ?_
        have h := congrArg (fun w : ComposableArrows _ _ => w.obj i) hy
        change ((freeChain K 0).app d y).obj i = ((leftChain c).app d z).obj i at h
        rw [freeChain_obj, leftChain_obj] at h
        rcases Fin.eq_zero_or_eq_succ (SSet.stdSimplex.asOrderHom z i) with h' | ⟨l, h'⟩ <;>
          rw [h'] at h
        · exact absurd h nofun
        · change SSet.stdSimplex.asOrderHom z i = 1
          rw [h', Subsingleton.elim l 0]
          rfl
      refine (congrArg ((SSet.yonedaEquiv.symm (e c).edge).app d) hz').trans ?_
      rw [NatTrans.naturality_apply]
      refine congrArg (X.map (SimplexCategory.const d.unop ⦋0⦌ 0).op) (Eq.trans ?_ (e c).tgt_eq)
      rw [← yonedaEquiv_symm_app_one])
    (fun c c' d z z' hz h => by
      have hobj : ∀ i, ((leftChain c).app d z).obj i = ((leftChain c').app d z').obj i := fun i =>
        congrArg (fun x : ComposableArrows _ _ => x.obj i) h
      simp only [leftChain_obj] at hobj
      obtain ⟨i, hi⟩ : ∃ i, SSet.stdSimplex.asOrderHom z i = 0 := by
        by_contra h0
        push Not at h0
        refine hz ⟨(Δ[0] : SSet.{u}).map (SimplexCategory.const d.unop ⦋0⦌ 0).op
          (SSet.stdSimplex.obj₀Equiv.symm 0), chain_ext fun i => ?_⟩
        obtain ⟨l, hl⟩ := Fin.exists_succ_eq.2 (h0 i)
        rw [freeChain_obj, leftChain_obj, ← hl, Fin.cases_succ, Subsingleton.elim l 0]
        rfl
      obtain rfl : c = c' := by
        have h := hobj i
        rw [hi, Fin.cases_zero] at h
        rcases Fin.eq_zero_or_eq_succ (SSet.stdSimplex.asOrderHom z' i) with h' | ⟨l, h'⟩ <;>
          rw [h'] at h
        · exact Join.left.inj h
        · exact absurd h nofun
      obtain rfl : z = z' := SSet.stdSimplex.ext _ _ fun i => by
        have h := hobj i
        rcases Fin.eq_zero_or_eq_succ (SSet.stdSimplex.asOrderHom z i) with h₁ | ⟨l, h₁⟩ <;>
          rcases Fin.eq_zero_or_eq_succ (SSet.stdSimplex.asOrderHom z' i) with h₂ | ⟨l', h₂⟩ <;>
          rw [h₁, h₂] at h
        · exact h₁.trans h₂.symm
        · exact absurd h nofun
        · exact absurd h nofun
        · exact h₁.trans ((congrArg Fin.succ (Subsingleton.elim l l')).trans h₂.symm)
      rfl)
  have htop : (⊤ : (nerve (Join K (Fin 1))).Subcomplex) ≤
      A ⊔ ⨆ c, Subcomplex.range (leftChain c) := fun d z _ => by
    rcases exists_chain (d := d.unop.len) z with ⟨w, hw⟩ | ⟨c, w, hw, -⟩
    · exact Or.inl ⟨w, hw⟩
    · exact Or.inr (le_iSup (fun c => Subcomplex.range (leftChain c)) c d ⟨w, hw⟩)
  refine ⟨Subcomplex.lift (𝟙 _) (fun d z _ => htop d trivial) ≫ H, ?_, fun c => ?_⟩
  · have hmem : nerveEquiv.symm (Join.right (0 : Fin 1) : Join K (Fin 1)) ∈ A.obj (op ⦋0⦌) :=
      ⟨SSet.stdSimplex.obj₀Equiv.symm 0, chain_ext fun i => rfl⟩
    exact ((congrArg (fun ψ => ψ.app _ ⟨_, hmem⟩) hA).trans
      (congrArg (fun r : ⦋0⦌ ⟶ ⦋0⦌ => X.map r.op x) (Subsingleton.elim _ (𝟙 _)))).trans (by simp)
  · have hedge : (leftChain c).app (op ⦋1⦌) (SSet.yonedaEquiv (𝟙 Δ[1])) =
        ComposableArrows.mk₁ (Join.edge c (0 : Fin 1)) := chain_ext fun i => by
      refine (leftChain_obj c _ i).trans ?_
      fin_cases i <;> rfl
    refine Eq.trans ?_ ((congrArg (fun ψ => ψ.app _ (SSet.yonedaEquiv (𝟙 Δ[1]))) (hc c)).trans
      (SSet.yonedaEquiv.apply_symm_apply (e c).edge))
    exact congrArg (fun z => H.app (op ⦋1⦌) z) (Subtype.ext hedge.symm)

end NerveCone

end InfinityCat
