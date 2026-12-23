/-
The images of blob diagrams in regions under gluings.
-/
import Canon.Lemmas.FurtherProofs.BlobAction.QuotientMaps
import Canon.Lemmas.FurtherProofs.BlobAction.RegionMaps
import Canon.Lemmas.FurtherProofs.BlobAction.RegionTop
import Canon.StatementNotions.PLBlobMaps

/-!
# The images of blob diagrams in regions under gluings

Gluing maps the blob diagrams in a region of `X` to blob diagrams in the image of the region, and
degenerate ones to degenerate ones.

## Main definitions

* `FurtherProofs.BlobAction.glueChains U h hC`: the map of the blob diagrams of the regions.
* `FurtherProofs.BlobAction.glueClasses U h hC`: the induced map modulo degenerate diagrams.
-/

open CategoryTheory Opposite PLBlob PLBlob.SystemOfFields PLBlob.LocalRelations PLBlob.SignedTuples

universe w

noncomputable section

namespace FurtherProofs.BlobAction

/-- The map of functors given by a chain map of tuples. -/
def tupleHom {k : Type w} [CommRing k] {α β : Type} {V : (Finset α)ᵒᵖ ⥤ ModuleCat.{w} k}
    {V' : (Finset β)ᵒᵖ ⥤ ModuleCat.{w} k} {P P' : Type} [Preorder P] [Preorder P']
    {W : P → ∀ S : Finset α, Submodule k (V.obj (op S))}
    {W' : P' → ∀ S : Finset β, Submodule k (V'.obj (op S))}
    {hW : ∀ {p q}, p ≤ q → ∀ Q, W p Q ≤ W q Q}
    {hres : ∀ p {Q R} (h : R ⊆ Q), ∀ x ∈ W p Q, res V h x ∈ W p R}
    {hW' : ∀ {p q}, p ≤ q → ∀ Q, W' p Q ≤ W' q Q}
    {hres' : ∀ p {Q R} (h : R ⊆ Q), ∀ x ∈ W' p Q, res V' h x ∈ W' p R}
    (φ : ∀ m, Chains V m →ₗ[k] Chains V' m)
    (hφ : ∀ m y, boundary V' m (φ (m + 1) y) = φ m (boundary V m y)) {f : P →o P'}
    (h : ∀ p m, ∀ y ∈ chainsIn (W p) m, φ m y ∈ chainsIn (W' (f p)) m) :
    CoefficientsHom (tupleCoefficients hW hres) (tupleCoefficients hW' hres') f where
  app m p := (φ m).restrict (h p m)
  res_app m _ q hpq y := tupleIncl_injective hW' hres' m (f q) <|
    (tupleIncl_res hW' hres' m _ _).trans (congrArg (φ m) (tupleIncl_res hW hres m hpq y)).symm
  d_app m _ y := Subtype.ext (hφ m y.1)

variable {n : ℕ} {S : SystemOfFields (n + 1)} {X W : Manifold (n + 1)} {K : Type w} [CommRing K]
  (U : LocalRelations S K) (h : GluingSequence X W) {C : Set (S.Field X.boundary)}
  {C' : Set (S.Field W.boundary)} (hC : ∀ x, S.bd x ∈ C → ∃ w, S.Splits h w x ∧ S.bd w ∈ C')

/-- Gluing blob diagrams. -/
def pushChains (m : ℕ) : Chains (U.labels C) m →ₗ[K] Chains (U.labels C') m :=
  ((U.push h hC).f m).hom

variable {U h}

theorem pushChains_gen {m : ℕ} {B : Fin m ↪ Blob X} {x : S.Field X} {y : S.Field W}
    {v : ∀ b : Blob X, S.Field b.ball →₀ K} (hx : U.IsDiagram C (entries B) x v)
    (hy : S.Splits h y x) :
    pushChains U h hC m (gen (U.labels C) B le_rfl (config U C (entries B) x v)) =
      gen (U.labels C') (B.trans (pushEmb h)) le_rfl
        (config U C' (entries (B.trans (pushEmb h))) y (S.pushLabels h.proj v)) :=
  U.push_chain h hC hx hy

theorem boundary_pushChains (m : ℕ) (y : Chains (U.labels C) (m + 1)) :
    boundary (U.labels C') m (pushChains U h hC (m + 1) y) =
      pushChains U h hC m (boundary (U.labels C) m y) := by
  have e : (U.push h hC).f (m + 1) ≫ (complex (U.labels C')).d (m + 1) m =
    (complex (U.labels C)).d (m + 1) m ≫ (U.push h hC).f m := (U.push h hC).comm (m + 1) m
  rw [complex_d, complex_d] at e
  exact congr(ModuleCat.Hom.hom $e y)

theorem isInside_push {r : Region S X} {m : ℕ} {B : Fin m ↪ Blob X} {x : S.Field X}
    {y w : S.Field W} (hr : r.IsInside (entries B) x) (hw : S.Splits h w r.field)
    (hy : S.Splits h y x) : (r.push hw).IsInside (entries (B.trans (pushEmb h))) y :=
  (Finset.map_map B (pushEmb h) Finset.univ ▸ hr.push hw hy :)

theorem pushChains_mem (p : WithTop (Region S X)) (m : ℕ) :
    ∀ y ∈ chainsIn (labelsBelow U C p) m,
      pushChains U h hC m y ∈ chainsIn (labelsBelow U C' (Region.glue h p)) m := by
  induction p using WithTop.recTopCoe with
  | top => exact fun y _ => (chainsIn_top (V := U.labels C') m).ge Submodule.mem_top
  | coe r =>
    refine chainsIn_le (N := (chainsIn (labelsBelow U C' (Region.glue h r)) m).comap
      (pushChains U h hC m)) fun B y hy => labelsIn_induction (N := ((chainsIn (labelsBelow U C'
        (Region.glue h r)) m).comap (pushChains U h hC m)).comap (gen (U.labels C) B le_rfl))
          (fun x v hr hx => ?_) hy
    obtain ⟨y, hy, -⟩ := hC x hx.1.2
    obtain ⟨w, hw, -⟩ := S.exists_splits h hy hr.bd_eq
    rw [Submodule.mem_comap, Submodule.mem_comap, pushChains_gen hC hx hy, Region.glue_coe hw]
    exact gen_mem_chainsIn_of_eq rfl (config_mem_labelsIn (isInside_push hr hw hy) _)

theorem IsDegenerate.push {D : Blob X} {m : ℕ} {B : Fin m ↪ Blob X}
    {v : ∀ b : Blob X, S.Field b.ball →₀ K} (hv : IsDegenerate D (entries B) v) :
    IsDegenerate (D.push h.isPart_proj) (entries (B.trans (pushEmb h)))
      (S.pushLabels h.proj v) := by
  have hB {b : Blob X} (hb : b ∈ entries B) :
      b.push h.isPart_proj ∈ entries (B.trans (pushEmb h)) :=
    (Finset.map_map B (pushEmb h) Finset.univ).subset (Finset.mem_map_of_mem (pushEmb h) hb)
  refine hv.imp ?_ ?_
  · rintro ⟨b, hb, b', hb', hbb', hbD, hbD'⟩
    exact ⟨_, hB hb, _, hB hb', (Blob.push_injective h.isPart_proj).ne hbb',
      (Blob.push_le_push_iff _).2 hbD, (Blob.push_le_push_iff _).2 hbD'⟩
  · rintro ⟨hD, e, e', he⟩
    refine ⟨hB hD, S.map (D.pushHomeo _) e, S.map (D.pushHomeo _) e', ?_⟩
    rw [pushLabels_push, he, Finsupp.mapDomain_sub, Finsupp.mapDomain_single,
      Finsupp.mapDomain_single]

theorem pushChains_mem_degenerate (p : WithTop (Region S X)) (m : ℕ) :
    ∀ y ∈ degenerateChains U C p m,
      pushChains U h hC m y ∈ degenerateChains U C' (Region.glue h p) m := by
  induction p using WithTop.recTopCoe with
  | top => exact fun _ _ => Submodule.mem_top
  | coe r =>
    refine generated_le (N := fun m => (degenerateChains U C' (Region.glue h r) m).comap
      (pushChains U h hC m)) (fun m y hy => ?_) (fun m => chainsIn_le fun B y hy => ?_) m
    · rw [Submodule.mem_comap, ← boundary_pushChains]
      exact boundary_mem_degenerateChains U C' _ m _ hy
    · refine iSup_le (a := ((degenerateChains U C' (Region.glue h r) m).comap
        (pushChains U h hC m)).comap (gen (U.labels C) B le_rfl)) (fun D =>
          degenerateLabels_induction fun x v hr hx hv => ?_) hy
      obtain ⟨y, hy, -⟩ := hC x hx.1.2
      obtain ⟨w, hw, -⟩ := S.exists_splits h hy hr.bd_eq
      rw [Submodule.mem_comap, Submodule.mem_comap, pushChains_gen hC hx hy, Region.glue_coe hw]
      exact mem_generated (gen_mem_chainsIn_of_eq rfl (config_mem_iSup (r := r.push hw)
        (Finset.mem_map_of_mem _ D.2) (isInside_push hr hw hy) hv.push))

variable (U h)

/-- Gluing the blob diagrams of the regions. -/
def glueChains : CoefficientsHom (regionChains U C) (regionChains U C') (Region.glue h) :=
  tupleHom (pushChains U h hC) (boundary_pushChains hC) (pushChains_mem hC)

/-- Gluing the blob diagrams of the regions modulo degenerate ones. -/
def glueClasses : CoefficientsHom (regionClasses U C) (regionClasses U C') (Region.glue h) :=
  (glueChains U h hC).mapQuotient fun m p _ => pushChains_mem_degenerate hC p m _

end FurtherProofs.BlobAction

end
